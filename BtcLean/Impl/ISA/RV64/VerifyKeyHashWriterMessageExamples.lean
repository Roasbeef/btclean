import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterMessageWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Both ordinary RV64 signing messages

  Opposite verifier inputs commit to the same transaction.
  These examples check the receiver and the mathematical result
  of finishing it before either linked Finalize call executes.

  Checked claims:
  * Both examples reach the same 172 bytes and receiver count.
  * Double hashing from either receiver gives the common digest.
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
open BtcLean.Sha256

/-- The actual linked writer reaches the digest setup with all
172 bytes and determines the common method-one digest. -/
def ExampleMessage (f : Fixture) (verdict : Bool) : Prop :=
  ∃ entry t : State, SelectedHash f.tx 2 f.coin f.hash f.signature.data 1 entry ∧
    localTest entry = verdict ∧ t.pc = coreRV64SignatureHashBase + 740 ∧
    readLE t.mem (context + 96) 8 = 172 ∧ Core.Sha.Buffered t.mem context allPreimage ∧
    sha256 (stateBytes (Core.Sha.finish t.mem context)) = allDigest

private theorem messageOf {f : Fixture} {verdict : Bool} (fields : AllFields f)
    (test : Script.scriptCheck .none allCoins 2 f.tx = verdict)
    (n : f.signature.data.length = 71)
    (same : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
      f.tx.body 2 1 = allPreimage) : ExampleMessage f verdict := by
  obtain ⟨⟨b, weight, member⟩, ordered, spent, _, _, _, last, _, digest⟩ := fields
  obtain ⟨entry, t, origin, localCheck, pc, count, live, result⟩ :=
    existsMessage_of_weight weight member ordered f.selected spent f.seq f.pk f.size f.same
      f.good last
  have ne : f.signature.data ≠ f.hash := fun h => by
    rw [h, f.size] at n
    contradiction
  rw [Spend.keyHashCode, ite_eq_right ne, same] at count live
  rw [all_preimages.2.2.2] at count
  exact ⟨entry, t, origin, localCheck.trans test, pc, count, live, result.trans digest⟩

/-- Both examples reach the same complete message but have opposite
verdicts on the original checker operands. -/
theorem messageExamples : ExampleMessage signedAll true ∧ ExampleMessage invalidAll false :=
  ⟨messageOf signedAll_fields signedAll_accepts (by decide +kernel) rfl,
    messageOf invalidAll_fields invalidAll_rejects (by decide +kernel) all_preimages.1⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
