import RattleZeroPushCall
import RattleBoxObserved
import BtcLean.Impl.ISA.Spend.ZeroSignatureEncoding

/-!
  # The physical Go slices after a zero-length signature push

  The signature has zero length in every case. OP_0 leaves a nil slice.
  A length-prefixed empty push leaves the pointer to the next token and
  the remaining capacity. The handler also passes the actual key slice.

  Checked claims:
  * The saved pointer, length and capacity come from the original signature token.
  * The physical return link, key pointer, length and capacity match the checked CALL.
  * Both decoder choices reach these same observations after 21 cycles.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readLE_store64 DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate window)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.EngineWitness (readable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Script (Token)
open _root_.X86.Decode (Dialect)

set_option maxRecDepth 131072

variable {op : UInt8} {m : Memory} {sig : List UInt8} {key : Token} {a s t : State}

/-- With a nonempty key following the zero-length signature, a nonzero
length opcode retains the pointer to the next token and its full capacity. -/
theorem zero_push_header (seq : Spend.ZeroSignaturePush sig op key) :
    let width := (Token.mk op []).byteSize
    sliceBase 0xc000 0 sig.length op = (if op = 0 then 0 else 0xc000 + word width) ∧
      sliceCapacity 0 sig.length op = (if op = 0 then 0 else word (sig.length - width)) := by
  obtain ⟨suffix, later, cases⟩ := Spend.ZeroSignaturePush.encodings.mp seq
  have pos : 0 < suffix.length := List.length_pos_iff.mpr fun h => by cases later.nil_iff.mp h
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  all_goals
    dsimp only [sliceBase, sliceCapacity, Token.byteSize, payloadBase]
    simp [Token.lengthFieldSize, Token.directPushLength, Btcd.RiscV.OpcodeTable.width,
      Nat.ne_of_gt pos, word]

/-- The handler saved the actual zero-length slice, passed the key at
its physical offset, and pushed the link to the error test. -/
def ZeroPushObserved (sig : List UInt8) (op : UInt8) (key : Token)
    (bias : Nat) (ram : Contents) (q : Regs) : Prop :=
  let width := (Token.mk op []).byteSize
  q.rip = btcdAMD64CheckPubKeyEncodingBase ∧
    q.gpr.get .rax = window 0 ∧ q.gpr.get .rsp = checkFrame + 288 ∧
    q.gpr.get .rbx = sliceBase 0xc000 width sig.length key.opcode ∧
    q.gpr.get .rcx = word key.data.length ∧
    q.gpr.get .rdi = sliceCapacity width sig.length key.opcode ∧
    ramWord bias ram (checkFrame + 288) = btcdAMD64OpcodeCheckSigBase + 2775 ∧
    ramWord bias ram (checkFrame + 704) = (if op = 0 then 0 else 0xc000 + word width) ∧
    ramWord bias ram (checkFrame + 648) = 0 ∧
    ramWord bias ram (checkFrame + 664) =
      (if op = 0 then 0 else word (sig.length - width))

/-- Physical RAM contains the return link and all three signature words
from the same call that supplies the key in the processor registers. -/
theorem observe_zero_push {bias : Nat} {initial q : Regs} {ram : Contents}
    (seq : Spend.ZeroSignaturePush sig op key)
    (pops : CheckSigPopped m sig ⟨op, []⟩ key a s)
    (call : ZeroEncodingCall sig op key a s t) (real : Realizes false bias initial t ram q) :
    ZeroPushObserved sig op key bias ram q := by
  obtain ⟨bytes, _, _, pc, regs, _⟩ := real
  obtain ⟨vm, data, length, capacity⟩ := call.args
  obtain ⟨ptr, n, cap⟩ := pops.signatureWords
  obtain ⟨base, size⟩ := zero_push_header seq
  refine ⟨pc.trans call.pc, (regs .rax (by decide)).trans vm,
    (regs .rsp (by decide)).trans call.frame.1, (regs .rbx (by decide)).trans data,
    (regs .rcx (by decide)).trans length, (regs .rdi (by decide)).trans capacity,
    ?_, ?_, ?_, ?_⟩
  all_goals rw [bytes.word (readable (by decide))]
  · exact call.link
  all_goals
    rw [call.memory]
    simp (disch := decide) only [saveSignature, readLE_store64, DisjointRead.read_field]
  · exact ptr.trans base
  · exact n
  exact cap.trans size

/-- The 21-cycle prefix reaches the physical observation for every tested
processor, aligned translation and initial flag word. It has a completion. -/
def ZeroPushRequest (sig : List UInt8) (op : UInt8) (key : Token) (s t : State) : Prop :=
  Runs false { s with flags := .unknown } t 21 ∧
    ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
      ∀ flags : _root_.X86.Flags,
        let initial := entryRegs s flags
        let post := fun ram q =>
          Realizes false bias initial t ram q ∧ ZeroPushObserved sig op key bias ram q
        RamRun bias post (ramImage bias s.mem) (cycles d.cpu 21 initial) ∧
          ∃ ram q, post ram q

/-- The original returned slice and checked call determine the actual
processor request on every allowed physical completion. -/
theorem zero_push_request (seq : Spend.ZeroSignaturePush sig op key)
    (pops : CheckSigPopped m sig ⟨op, []⟩ key a s)
    (call : ZeroEncodingCall sig op key a s t)
    (run : Runs false { s with flags := .unknown } t 21) :
    ZeroPushRequest sig op key s t := by
  refine ⟨run, ?_⟩
  intro d bias cpu page flags
  have user : s.pc.toNat < 2 ^ 47 := by rw [pops.pc]; decide
  have first := realizes_entry (tls := false) { s with flags := .unknown } bias flags
    rfl user (by intro h; contradiction)
  have path := (run cpu page first).mono
    (fun _ _ real => And.intro real (observe_zero_push seq pops call real))
  exact ⟨path, path.result⟩

#assert_axioms zero_push_header
#assert_axioms observe_zero_push
#assert_axioms zero_push_request

end BtcLean.Impl.ISA.X86.Rattle
