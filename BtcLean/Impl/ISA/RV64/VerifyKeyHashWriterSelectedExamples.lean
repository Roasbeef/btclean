import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSelectedWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Both RV64 ordinary spends reach their selected script

  Input two follows two complete nonselected inputs. The independent
  signing preimage includes neither of those unlocking scripts.

  Checked claims:
  * The two live positions agree on input two at the script test.
  * Both receivers hold exactly the first 123 signing bytes.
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
open Core.Legacy (inputPrefix)


/-- At the comparison, input two is both active and selected
and the stream matches the first 123 bytes of the independent example. -/
def ExampleSelected (f : Fixture) (verdict : Bool) : Prop :=
  ∃ entry t : State, SelectedHash f.tx 2 f.coin f.hash f.signature.data 1 entry ∧
    localTest entry = verdict ∧
    t.pc = coreRV64SignatureHashBase + 588 ∧ t.regs 22 = 2 ∧
    t.regs 24 = 208 ∧ t.regs 27 = 2 ∧
    readLE t.mem (context + 96) 8 = 123 ∧
    Core.Sha.Buffered t.mem context (allPreimage.take 123)

private theorem selectedOf {f : Fixture} {verdict : Bool} (fields : AllFields f)
    (test : Script.scriptCheck .none allCoins 2 f.tx = verdict)
    (len : (inputPrefix f.tx.body 1).length = 5) (n : f.signature.data.length = 71)
    (same : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
      f.tx.body 2 1 = allPreimage) : ExampleSelected f verdict := by
  obtain ⟨⟨b, weight, member⟩, ordered, spent, _, _, _, last, _⟩ := fields
  obtain ⟨entry, t, origin, localCheck, pc, walk, offset, chosen, count, live⟩ :=
    existsSelectedPoint_of_weight weight member ordered f.selected spent f.seq f.pk f.size f.same
      f.good last
  have ne : f.signature.data ≠ f.hash := fun h => by
    rw [h, f.size] at n
    contradiction
  rw [len] at count live
  rw [Spend.keyHashCode, ite_eq_right ne, same] at live
  exact ⟨entry, t, origin, localCheck.trans test, pc, walk, offset, chosen, count, live⟩

/-- Both examples reach the same selected outpoint boundary with
different verdicts for the checker's original operands. -/
theorem selectedPointExamples :
    ExampleSelected signedAll true ∧ ExampleSelected invalidAll false :=
  ⟨selectedOf signedAll_fields signedAll_accepts rfl (by decide +kernel) rfl,
    selectedOf invalidAll_fields invalidAll_rejects rfl (by decide +kernel) all_preimages.1⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
