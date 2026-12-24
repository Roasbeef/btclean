import BtcLean.Impl.ISA.RV64.VerifyStackRegion
import BtcLean.Impl.ISA.RV64.VerifyVectorSignature
import BtcLean.Impl.ISA.RV64.EvalPayloadSequencePosition

/-!
  # The two operands of OP_CHECKSIG on the locking interpreter's stack

  The signature helper states its inputs as one store of two vectors. The
  loop invariant of the locking interpreter gives that store directly.

  Checked claims:
  * The two operands are owned vectors in an array of any capacity.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open Eval.Payload.Sequence (Position)
open Verify (child)
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open KeyHash (StackRoom SignatureStore)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory} {c : State} {signature key : List UInt8}
  {p q array buf stop cursor : Word} {room cap index : Nat}

/-- The loop invariant with two items gives the helper's store. -/
theorem operands (at' : Position permissions lockLive (0 + coreRV64EvalScriptBase) (child sp)
      0x6028 0xc0ffee stop r m [(p, signature), (q, key)] array room buf cap cursor c index)
    (dst : r 10 = sp + 56) (enough : 2 ≤ room) (most : room ≤ 2000)
    (signed : 0 < signature.length) :
    letI : StackRoom (BitVec 64) := ⟨room, buf, cap, enough, most⟩
    SignatureStore c.mem signature key p q array := by
  let _ : StackRoom (BitVec 64) := ⟨room, buf, cap, enough, most⟩
  have full := KeyHash.slots_of_store at'.stack
  rw [dst] at full
  obtain ⟨pos, fits, header, ⟨bytes, owned, slots⟩, buffer⟩ := full
  exact ⟨⟨pos, fits, header, ⟨bytes, owned.restrict moreLive,
    StackItems.restrictFresh slots fun _ => StackItems.mono moreLive⟩,
    StackItems.restrictFresh buffer fun _ gap => gap.imp_left (StackItems.mono moreLive)⟩,
    signed⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
