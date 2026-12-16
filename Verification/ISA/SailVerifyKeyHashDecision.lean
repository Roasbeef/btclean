import SailVerifyKeyHashEquality
import BtcLean.Impl.ISA.RV64.VerifyKeyHashMismatch
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckSig

/-!
  # Paired RV64 EQUALVERIFY decision

  The saved comparison bit selects either an empty Boolean or
  the one-byte allocated vector. The linked caller then branches
  to the failing handler or the success pop.

  Checked claims:
  * Both branches use paired instructions and precisely the
    allocation response of the nonempty case.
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

variable {hash signature key : List UInt8} {ptr address array : Word}
  {s t : State}

/-- Only the nonempty Boolean requires the checked allocation
and the actual returned one-byte buffer. -/
theorem prepare {keep : Word → Prop} {bit : Bool} (ready : BooleanReady keep bit s t) :
    Across s t := by
  have path := ready.1
  split at path
  · obtain ⟨_, trace, pc, _, _, _, _, _, _, reply, _⟩ := path
    exact (checked trace).tail (.inr ⟨reply, .inl pc⟩)
  exact checked path

variable [Core.CallerMemory (BitVec 64)]

/-- The comparison decision pairs through the Boolean stores to
the selected branch and preserves the loaded images. -/
theorem decision (images : Loaded permissions Images s.mem)
    (run : Decided hash signature key ptr address array s t) :
    PairedPath s t ∧ Loaded permissions Images t.mem := by
  obtain ⟨_, filled, branch⟩ := run.1
  obtain ⟨_, setup, store⟩ := filled.1
  obtain ⟨_, choice, ready⟩ := setup.2.1
  have path := (((checked choice.1).trans (prepare ready)).trans (checked store)).trans
    (checked branch)
  obtain ⟨kept, walk⟩ := paired images path
  exact ⟨walk (by rw [run.2.1]; unfold decisionTarget; split <;> decide), kept⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.prepare
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.decision

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
