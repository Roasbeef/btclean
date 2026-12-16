import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputsWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Both ordinary RV64 spends through all outputs

  The examples differ in a byte of the signature. Both writers
  reach the lock-time load with the same complete output prefix.

  Checked claims:
  * The original checker operands give opposite Script verdicts.
  * The SHA count and stream agree on the first 164 signing bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
open Spend.LegacyHashExample


/-- The actual linked writer reaches lock time with the first
164 bytes of the common method-one preimage in the receiver. -/
def ExampleOutputs (f : Fixture) (verdict : Bool) : Prop :=
  ∃ entry t : State, SelectedHash f.tx 2 f.coin f.hash f.signature.data 1 entry ∧
    localTest entry = verdict ∧ t.pc = coreRV64SignatureHashBase + 710 ∧
    readLE t.mem (context + 96) 8 = 164 ∧ Core.Sha.Buffered t.mem context (allPreimage.take 164)

private theorem outputsOf {f : Fixture} {verdict : Bool} (fields : AllFields f)
    (test : Script.scriptCheck .none allCoins 2 f.tx = verdict)
    (n : f.signature.data.length = 71)
    (same : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
      f.tx.body 2 1 = allPreimage) : ExampleOutputs f verdict := by
  obtain ⟨⟨b, weight, member⟩, ordered, spent, _, _, _, last, _⟩ := fields
  obtain ⟨entry, t, origin, localCheck, pc, count, live⟩ :=
    existsOutputs_of_weight weight member ordered f.selected spent f.seq f.pk f.size f.same
      f.good last
  have ne : f.signature.data ≠ f.hash := fun h => by
    rw [h, f.size] at n
    contradiction
  rw [Spend.keyHashCode, ite_eq_right ne, same, all_preimages.2.2.2] at count live
  exact ⟨entry, t, origin, localCheck.trans test, pc, count, live⟩

/-- Both examples reach the same signing prefix but have opposite
verdicts on the original checker operands. -/
theorem outputsExamples : ExampleOutputs signedAll true ∧ ExampleOutputs invalidAll false :=
  ⟨outputsOf signedAll_fields signedAll_accepts (by decide +kernel) rfl,
    outputsOf invalidAll_fields invalidAll_rejects (by decide +kernel) all_preimages.1⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
