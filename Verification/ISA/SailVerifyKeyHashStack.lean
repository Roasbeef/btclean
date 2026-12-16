import SailVerifyKeyHashReturned
import BtcLean.Impl.ISA.RV64.VerifyKeyHashAfterOperands

/-!
  # RV64 paired path to the equality operands

  The interpreter drops the key copy before reusing its payload
  slot for the computed digest. It later uses the remaining stack
  slot for the literal commitment in the locking program.

  Checked claims:
  * Each release acts on the actual earlier payload.
  * The digest and the 20-byte commitment reach adjacent stack
    slots using the original reader, allocator and copy services.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array fresh : Word}
  {out t z : State}

/-- The digest replaces the duplicate through the reached release,
new allocation, bulk copy and release of the reader buffer. -/
theorem replace (stack : Stacked ptr address array fresh signature key out t) : Across out t := by
  obtain ⟨_, copy, done⟩ := stack.1
  obtain ⟨_, _, alloc, setup, _, _, bulk, _⟩ := copy
  obtain ⟨_, _, _, _, dropped, path, newPC, _, _, _, _, _, _, newReply, _⟩ := alloc
  obtain ⟨_, before, deletePC, _, _, _, _, _, _, _, _, _, dropReply, _⟩ := dropped
  obtain ⟨_, _, toFree, releasePC, _, _, _, _, _, _, _, _, _, reply, _, tail, _⟩ := done
  have reused := ((CoreSequence.release before deletePC dropReply).trans (checked path)).tail
    (.inr ⟨newReply, .inl newPC⟩)
  have copied := (checked setup).trans (CoreSequence.bulk bulk)
  have released := (CoreSequence.release toFree releasePC reply).trans (checked tail)
  exact (reused.trans copied).trans released

/-- The paired client uses the reader allocation and spare-slot
copy to push the locking script's literal after the computed digest. -/
theorem operands (push : PushedCommitment hash signature key ptr address array fresh out z) :
    Across out z := by
  obtain ⟨_, read, placed⟩ := push.1
  obtain ⟨_, _, stack, step, _, literal⟩ := read.1
  obtain ⟨_, ⟨_, _, alloc, copy, done⟩, last⟩ := placed.1
  have scanned := ((replace stack).trans (checked step.1)).trans (CoreSequence.allocate literal.1)
  have appended := (CoreSequence.allocate alloc).trans (CoreSequence.spareCopy copy)
  exact ((scanned.trans appended).trans (checked done)).trans (checked last)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.replace
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.operands

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
