import SailExecuteKeyRipemdWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-!
  # Reading the selected key digest before the commitment push

  The selected spend returns to Step with the measured key digest
  regardless of whether the locking commitment agrees. Use the
  matching signed and changed-signature fixtures to observe the
  same commitment despite their different signatures.

  Checked claims:
  * Every paired return has the measured digest in the third slot.
  * Each example retains a complete paired witness for every
    triple of scratch memories.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend.LegacyHashExample
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierMemory)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {P : State → State → Prop}

/-- From the selected spend, every admitted response returns to
Step with the measured third slot containing the public key digest.
The supplied locking commitment need not match it. -/
theorem keyDigest_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    ThroughDigest tx coins i input coin h signature key
      (fun _ z => DigestView z tx.body i (Hash160.hash160 key.data)) := by
  apply (digest_of_weight weight member selected spent unlock pk size).extend
  exact fun _ _ _ resumed _ => resumed.reads

/-- The paired return specializes to the original checked client's
HASH160 milestone in the same selected transaction memory. -/
theorem ThroughDigest.step (run : ThroughDigest tx coins i input coin h signature key P) :
    EngineWitness.KeyHash.HashStepIn (verifierMemory tx.body i input input.scriptSig.code.val h)
      i input.scriptSig.code.val h signature key := by
  apply run.client.continueWith
  rintro _ _ _ _ ⟨z, result, _⟩
  exact ⟨z, result⟩

/-- Every response on this matching fixture reaches a top item
equal to its commitment, and each independent choice of scratch
has a connected invocation that realizes the same readback. -/
def DigestExample (f : Fixture) : Prop :=
  ThroughDigest f.tx allCoins 2 f.input f.coin f.hash f.signature f.key
      (fun _ z => DigestView z f.tx.body 2 f.hash) ∧
    ∀ first second third, ∃ c z,
      DigestRun f.tx allCoins 2 f.input f.coin f.hash f.signature f.key first second third c z ∧
      DigestView z f.tx.body 2 f.hash

private theorem digestExample {f : Fixture} (fields : AllFields f) : DigestExample f := by
  obtain ⟨⟨_, weight, member⟩, _, spent, _⟩ := fields
  have run := keyDigest_of_weight weight member f.selected spent f.seq f.pk f.size
  rw [f.same] at run
  exact ⟨run, run.witness⟩

/-- The two transactions differ in the signature, and both
reach Step with the same computed digest in the third slot. -/
theorem digestExamples :
    signedAll.signature.data ≠ invalidAll.signature.data ∧ signedAll.hash = invalidAll.hash ∧
    DigestExample signedAll ∧ DigestExample invalidAll :=
  ⟨all_preimages.2.1, rfl, digestExample signedAll_fields, digestExample invalidAll_fields⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.keyDigest_of_weight
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughDigest.step
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.digestExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
