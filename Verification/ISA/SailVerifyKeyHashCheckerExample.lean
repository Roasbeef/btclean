import SailVerifyKeyHashChecker

/-!
  # Witnessing the paired RV64 checker and its inputs

  Checked claims:
  * Every matching two-push fixture reaches the actual virtual
    method with its own stack and a measured script-code readback.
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

open Spend.LegacyHashExample (Fixture signedAll invalidAll)

/-- The original transaction memory supplies the checker bound
to the observed hash, signature, key and indirect call. -/
def ReachedChecker (f : Fixture) : Prop :=
  let supplied := Core.Legacy.caller f.tx 2 f.coin
  ∃ ptr address array fresh, ∃ x out last z t w : State,
    @Observed supplied f.input.scriptSig.code.val f.hash f.signature.data f.key.data
      ptr address array fresh x out last ∧
    @AtHandler supplied f.hash f.signature.data f.key.data ptr address array last z ∧
    @CheckerCall supplied f.hash f.signature.data f.key.data ptr address array z t w ∧
    w.pc = coreRV64CheckECDSASignatureBase ∧ w.regs 1 = coreRV64EvalCheckSigBase + 530 ∧
    ShaReply.argument w.mem (w.regs 13) (readLE w.mem (w.regs 13 + 28) 4) =
      Spend.keyHashCode f.hash f.signature.data

/-- A complete pair of pushes reaches the actual call with its
measured arguments, return link and original hash choices. -/
theorem reachedChecker (f : Fixture) : ReachedChecker f := by
  let supplied := Core.Legacy.caller f.tx 2 f.coin
  have run := reachCheckerCall f.seq f.pk f.size f.same
  obtain ⟨ptr, address, array, fresh, x, out, last, z, observed, entered, t, w, step, bytes⟩ :=
    run.witness
  exact ⟨ptr, address, array, fresh, x, out, last, z, t, w, observed, entered, step,
    step.2.1.pc, step.2.1.args.1, bytes⟩

/-- Both ALL fixtures supply their actual signing code to the checker. -/
theorem allCheckers : ReachedChecker signedAll ∧ ReachedChecker invalidAll :=
  ⟨reachedChecker _, reachedChecker _⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.reachedChecker
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.allCheckers

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
