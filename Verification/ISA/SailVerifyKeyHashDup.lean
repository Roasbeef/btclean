import SailVerifyDupCalls
import SailVerifySplitInitial
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWrite

/-!
  # Core's RV64 duplicate of the unlocking key

  The verifier has both a signature and a public key when OP_DUP
  needs a third slot. The checked growth helper releases the old
  array. The interpreter separately releases its temporary.

  Checked claims:
  * The reached duplicate step consists of checked instructions
    and calls to the same allocator, copy and release services.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

/-- The temporary copy, two-slot growth and final release form one
path from OP_DUP entry to the next interpreter iteration. -/
theorem duplicate {old address array fresh : Word} {items : Core.StackItems.Items}
    {key : List UInt8} {v w : State}
    (step : Eval.Dup.Step permissions live respond coreRV64EvalScriptBase 0x5300
      (Verify.child sp) old address array fresh items key v w) : Across v w := by
  obtain ⟨_, _, _, _, start, growth, release, path⟩ := step
  obtain ⟨_, _, request, copy, invoke⟩ := start
  obtain ⟨_, deletion, reply, _⟩ := release
  have moved := (CoreSequence.allocate request).trans (CoreDup.copy copy)
  have grown := (checked invoke).trans (CoreSequence.fullCalls growth)
  have returned := CoreSequence.release deletion.1 deletion.2.1 reply
  exact ((moved.trans grown).trans returned).trans (checked path)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.duplicate

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
