import RattleErrorReturn
import RattleEncodingRequest
import BtcLean.Impl.ISA.X86.EngineWitnessDerReturn

/-!
  # The processor resumes at the conversion response

  The external conversion model provides the resume state. Its
  saved stack, return address and protected bytes supply the actual
  inputs to the checked return block.

  Checked claims:
  * The processor starts at the service response and yields the
    existing DerReturned witness at the parser's saved link.
  * The physical parser state contains the selected boxed error.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)

variable {s t : State} {sp : Word}
variable {flags : BtcLean.Script.Flags} {sig : List UInt8}
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.X86.Execute (EncodingReturned)

open BtcLean.Impl.ISA.Spend (PushSequence)
open BtcLean.Impl.ISA.RV64.EngineWitness (live old window separate outside)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {i : Nat} {signature key : BtcLean.Script.Token} {method : UInt8}
  {a u v : State}

open BtcLean.Impl.ISA.Spend (DerFailure)
open BtcLean.Impl.ISA.X86.Execute (derOffset)

open BtcLean.Impl.ISA.Tokenizer (errorType)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Execute (derLink)
open BtcLean.Impl.ISA.Spend.DerFailure (localError)

variable {fault : DerFailure} {z c : State}

variable {scratch : Memory} {back y : State}

/-- The checked processor return from a service reply yields the
linked return witness at exactly the epilogue's cycle count. -/
theorem btcd_error_return
    (entry : EncodingRequest m flags i signature key t u method)
    (run : DerErrorEntry u z fault) (reply : DerReply fault scratch z c back) :
    Segment permissions back (fun k y =>
      k = errorExitCycles fault ∧ DerReturned fault scratch u z c back y) := by
  have image := (entry.code (base := btcdAMD64CheckSignatureEncodingBase)
    (bytes := btcdAMD64CheckSignatureEncoding) 2 rfl).after
      (run.kept.trans (reply.box.kept.trans reply.kept))
  have pc : back.pc = btcdAMD64CheckSignatureEncodingBase + derLink fault := by
    rw [reply.result]
    exact reply.box.link
  have sp : back.regs 4 = valueFrame := by
    rw [reply.result]
    change c.regs 4 + 8 = _
    rw [reply.box.stack]
    rfl
  have done := signature_error_exit (r := back.regs) (f := back.flags) (fs := back.fsBase)
    fault image.1 image.2.1 (readable (by decide)) sp (by decide)
    (reply.base run) (reply.linkToParser run entry) (by decide)
  rw [← pc] at done
  apply Segment.mono done
  rintro k y ⟨ret, count, addr, top, bp, thread, fs, lo, hi, mem, tag, obj⟩
  rw [reply.result] at thread obj fs lo hi
  obtain ⟨_, _, base, l, h⟩ := reply.box.thread
  exact ⟨count, run, reply, ret, addr, top, bp, thread.trans reply.guard.1,
    fs.trans (base.trans run.thread.2.1), lo.trans (l.trans run.thread.2.2.1),
    hi.trans (h.trans run.thread.2.2.2), mem, tag, obj⟩

/-- The parser sees the script error interface, the converted object
address and the exact code, message pointer and length through RBX. -/
def ObservedError (u : State) (fault : DerFailure) (bias : Nat) (ram : Contents) (q : Regs) : Prop :=
  q.rip = btcdAMD64ParseBaseSigAndPubkeyBase + 269 ∧ q.gpr.get .rsp = valueFrame + 56 ∧
    q.gpr.get .rbp = u.regs 5 ∧ q.gpr.get .r14 = 0x6000 ∧
    q.gpr.get .rax = btcdAMD64ErrorITabBase ∧ q.gpr.get .rbx = window 5 ∧
    ramWord bias ram (q.gpr.get .rbx) = word fault.code ∧
    ramWord bias ram (q.gpr.get .rbx + 8) = fault.message.2.1 ∧
    ramWord bias ram (q.gpr.get .rbx + 16) = fault.message.2.2

/-- Every physical realization of the failure return exposes the
saved parser frame and the exact boxed error in RAM. -/
theorem observe_error {ram : Contents} {bias : Nat} {q initial : Regs}
    (ret : DerReturned fault scratch u z c back y)
    (realized : Realizes false bias initial y ram q) : ObservedError u fault bias ram q := by
  obtain ⟨memory, _, _, pc, same, _⟩ := realized
  obtain ⟨number, pointer, length⟩ := ret.fields
  have span : UserSpan permissions.readable (window 5) 24 := readable (by decide)
  refine ⟨pc.trans ret.pc, (same .rsp (by decide)).trans ret.stack,
    (same .rbp (by decide)).trans ret.base, (same .r14 (by decide)).trans ret.thread,
    (same .rax (by decide)).trans ret.tag, (same .rbx (by decide)).trans ret.object, ?_⟩
  rw [(same .rbx (by decide)).trans ret.object]
  exact ⟨(memory.word (atPtr := window 5) (permit := permissions.readable)
      (by simpa using span.field 0 8 (by decide))).trans number,
    (memory.word (span.field 8 8 (by decide))).trans pointer,
    (memory.word (span.field 16 8 (by decide))).trans length⟩

#assert_axioms btcd_error_return
#assert_axioms observe_error

end BtcLean.Impl.ISA.X86.Rattle
