import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputsWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # The two ordinary RV64 spends after all signing inputs

  Both transactions select their third input. The original
  unlocking scripts differ, but both writers supply the same
  processed locking script and preserve all three sequences.

  Checked claims:
  * The output decision sees all three input records.
  * Both receivers hold exactly the first 153 signing bytes.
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


/-- At the output test, all three inputs have been written and
the receiver holds the first 153 bytes of the independent example. -/
def ExampleInputs (f : Fixture) (verdict : Bool) : Prop :=
  ∃ entry t : State, SelectedHash f.tx 2 f.coin f.hash f.signature.data 1 entry ∧
    localTest entry = verdict ∧
    t.pc = coreRV64SignatureHashBase + 690 ∧ t.regs 22 = 3 ∧
    t.regs 24 = 312 ∧ t.regs 27 = 2 ∧
    readLE t.mem (context + 96) 8 = 153 ∧
    Core.Sha.Buffered t.mem context (allPreimage.take 153)

private theorem inputsOf {f : Fixture} {verdict : Bool} (fields : AllFields f)
    (test : Script.scriptCheck .none allCoins 2 f.tx = verdict)
    (len : (inputPrefix f.tx.body 1).length = 5) (n : f.signature.data.length = 71)
    (same : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
      f.tx.body 2 1 = allPreimage) : ExampleInputs f verdict := by
  obtain ⟨⟨b, weight, member⟩, ordered, spent, _, _, _, last, _⟩ := fields
  obtain ⟨entry, t, origin, localCheck, pc, walk, offset, chosen, count, live⟩ :=
    existsInputs_of_weight weight member ordered f.selected spent f.seq f.pk f.size f.same
      f.good last
  have ne : f.signature.data ≠ f.hash := fun h => by
    rw [h, f.size] at n
    contradiction
  have rows : f.tx.body.inputs.val.length = 3 := ordered.symm
  rw [rows] at walk offset
  rw [len, rows, Spend.keyHashCode_length f.size, ite_eq_right ne] at count live
  rw [Spend.keyHashCode, ite_eq_right ne, same] at live
  exact ⟨entry, t, origin, localCheck.trans test, pc, walk, offset, chosen, count, live⟩

/-- Both examples reach the same output decision with
different verdicts for the checker's original operands. -/
theorem inputsExamples :
    ExampleInputs signedAll true ∧ ExampleInputs invalidAll false :=
  ⟨inputsOf signedAll_fields signedAll_accepts rfl (by decide +kernel) rfl,
    inputsOf invalidAll_fields invalidAll_rejects rfl (by decide +kernel) all_preimages.1⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
