import RattleEncodingContinuation
import BtcLean.Impl.ISA.X86.EngineWitnessDerBox

/-!
  # The x86 conversion request as four physical words

  The runtime sees one return address and a three-word local object.
  The memory projection below reads the physical address list used by
  Rattle. It accounts for the page-aligned bias of the shared RAM.

  Checked claims:
  * Every permitted physical word agrees with the little-endian load.
  * The conversion receives exactly the descriptor, error number,
    message pointer, length and continuation that the caller supplied.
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

variable {ram : Contents} {bias : Nat} {q initial : Regs}

/-- Read one 64-bit word from the contiguous physical RAM image. -/
def ramWord (bias : Nat) (ram : Contents) (atPtr : Word) : Word :=
  ram.read 64 (List.range' (bias + atPtr.toNat) 8)

/-- A permitted eight-byte span has the same word in physical RAM
and in the linked checker's byte memory. -/
theorem Backs.word {atPtr : Word} {permit : Word → Prop}
    (back : Backs bias ram m) (allow : UserSpan permit atPtr 8) :
    ramWord bias ram atPtr = readLE m atPtr 8 := by
  have reply := (back.bytes allow).reply (by decide)
  rw [List.length_range'] at reply
  exact reply

/-- The physical request and its stack words at the first runtime instruction. -/
def ObservedBox (fault : DerFailure) (bias : Nat) (ram : Contents) (q : Regs) : Prop :=
  q.rip = btcdAMD64ConvTBase ∧ q.gpr.get .rsp = derSlot ∧
    q.gpr.get .rax = errorType btcdAMD64ErrorITab ∧ q.gpr.get .rbx = derSlot + 24 ∧
    ramWord bias ram (q.gpr.get .rsp) = btcdAMD64CheckSignatureEncodingBase + derLink fault ∧
    ramWord bias ram (q.gpr.get .rbx) = word fault.code ∧
    ramWord bias ram (q.gpr.get .rbx + 8) = fault.message.2.1 ∧
    ramWord bias ram (q.gpr.get .rbx + 16) = fault.message.2.2

/-- Reading the actual physical stack and source pointer of a realized
request yields the checked continuation and the fault-specific object. -/
theorem observe_box (request : DerBoxCall fault z c)
    (endAt : Realizes false bias initial c ram q) : ObservedBox fault bias ram q := by
  obtain ⟨back, _, _, pc, same, _⟩ := endAt
  obtain ⟨span, number, pointer, size⟩ := request.fields
  have stack : UserSpan permissions.readable (c.regs 4) 8 := by
    rw [request.stack]
    exact readable (by decide)
  refine ⟨pc.trans request.pc, (same .rsp (by decide)).trans request.stack,
    (same .rax (by decide)).trans request.descriptor,
    (same .rbx (by decide)).trans request.source, ?_⟩
  rw [same .rsp (by decide), same .rbx (by decide)]
  exact ⟨(back.word stack).trans request.link,
    (back.word (atPtr := c.regs 3) (permit := permissions.readable)
      (by simpa using span.field 0 8 (by decide))).trans number,
    (back.word (span.field 8 8 (by decide))).trans pointer,
    (back.word (span.field 16 8 (by decide))).trans size⟩

#assert_axioms Backs.word
#assert_axioms observe_box

end BtcLean.Impl.ISA.X86.Rattle
