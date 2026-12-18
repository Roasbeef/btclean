import SailVerifyKeyHashSingle
import SailVerifyKeyHashSelected
import BtcLean.Impl.ISA.Spend.LegacyHashInvalidPair

/-!
  # A common returned SINGLE digest for opposite expected results

  Checked claims:
  * Both full-width signatures reach the checker after the hash
    return on the actual transaction and the same measured digest.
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

open Spend.LegacyHashExample

/-- The linked checker sees the constant digest from the selected
invocation and the expected test on those actual operands. -/
def ReturnedSingle (f : Fixture) (verdict : Bool) : Prop :=
  let supplied := Core.Legacy.caller f.tx 2 f.coin
  ∃ ptr address array fresh, ∃ x out last z t w reply : State,
    @Observed supplied f.input.scriptSig.code.val f.hash f.signature.data f.key.data
      ptr address array fresh x out last ∧
    @AtHandler supplied f.hash f.signature.data f.key.data ptr address array last z ∧
    SingleCall f.tx 2 f.coin f.hash f.signature.data f.key.data 0x83 verdict
      ptr address array z t w reply ∧
    reply.pc = coreRV64CheckECDSASignatureBase + 316 ∧
    ShaReply.argument reply.mem (reply.regs 10) 32 = Script.Sighash.one.bytes ∧
    returnedTest reply = verdict

/-- The selected caller and original service choices witness
the checked return and its actual digest argument. -/
theorem returnedSingle (f : Fixture) {coins : List Coin} {verdict : Bool}
    (member : ∃ b : BtcLean.Block, b.WeightWithinLimit ∧ f.tx ∈ b.txs.val)
    (ordered : coins.length = f.tx.body.inputs.val.length) (spent : coins[2]? = some f.coin)
    (last : f.signature.data.getLast? = some 0x83) (missing : f.tx.body.outputs.val.length ≤ 2)
    (expected : Script.scriptCheck .none coins 2 f.tx = verdict) :
    ReturnedSingle f verdict := by
  let supplied := Core.Legacy.caller f.tx 2 f.coin
  obtain ⟨_, weight, mem⟩ := member
  have run := reachSingle weight mem ordered f.selected spent f.seq f.pk f.size f.same
    f.good last (by decide) missing
  rw [expected] at run
  obtain ⟨ptr, address, array, fresh, x, out, s, z, observed, entered, t, w, reply, call⟩ :=
    run.witness
  refine ⟨ptr, address, array, fresh, x, out, s, z, t, w, reply, observed, entered, call, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, resumed, digest, test⟩ := call
  rw [Script.Sighash.legacy_single_bug _ _ (by decide) missing] at digest
  exact ⟨resumed.pc, digest, test⟩

/-- Both weighted examples use the same method and hash return,
while their expected signature tests have opposite results. -/
theorem returnedSingles :
    ReturnedSingle signedSingle true ∧ ReturnedSingle invalidSingle false := by
  have member : ∃ b : BtcLean.Block, b.WeightWithinLimit ∧ signedSingle.tx ∈ b.txs.val :=
    ⟨⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[signedSingle.tx], by decide⟩⟩, by decide +kernel, .head _⟩
  exact ⟨returnedSingle signedSingle (coins := signedCoins) member rfl rfl
    signedSingle_fields.2.1 signedSingle_fields.2.2.2 signedSingle_accepts,
    returnedSingle invalidSingle (coins := invalidCoins) invalidSingle_member rfl rfl
    invalidSingle_fields.2.1 invalidSingle_fields.2.2.2.1 invalidSingle_rejects⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.returnedSingle
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.returnedSingles

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
