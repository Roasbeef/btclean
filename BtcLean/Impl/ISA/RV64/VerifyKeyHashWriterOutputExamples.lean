import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Both ordinary RV64 spends through the output count

  These examples differ in a signature byte. The commitment
  still contains the same counted transaction outputs.

  Checked claims:
  * One output remains in both count registers.
  * The receivers hold the same first 154 signing bytes.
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


/-- The call has returned with an output count of one and the
first 154 bytes, ending immediately before the amount. -/
def ExampleOutputCount (f : Fixture) (verdict : Bool) : Prop :=
  ∃ entry t : State, SelectedHash f.tx 2 f.coin f.hash f.signature.data 1 entry ∧
    localTest entry = verdict ∧
    t.pc = coreRV64SignatureHashBase + 1126 ∧ t.regs 18 = 1 ∧
    readLE t.mem (context + 96) 8 = 154 ∧
    Core.Sha.Buffered t.mem context (allPreimage.take 154)

private theorem countedOf {f : Fixture} {verdict : Bool} (fields : AllFields f)
    (test : Script.scriptCheck .none allCoins 2 f.tx = verdict)
    (len : (inputPrefix f.tx.body 1).length = 5) (n : f.signature.data.length = 71)
    (outputs : f.tx.body.outputs.val.length = 1)
    (same : Script.Sighash.legacyPreimage (Script.payToPubKeyHashScript f.hash)
      f.tx.body 2 1 = allPreimage) : ExampleOutputCount f verdict := by
  obtain ⟨⟨b, weight, member⟩, ordered, spent, _, _, _, last, _⟩ := fields
  obtain ⟨entry, t, origin, localCheck, pc, rows, count, live⟩ :=
    existsOutputCount_of_weight weight member ordered f.selected spent f.seq f.pk f.size f.same
      f.good last
  have ne : f.signature.data ≠ f.hash := fun h => by
    rw [h, f.size] at n
    contradiction
  have inputs : f.tx.body.inputs.val.length = 3 := ordered.symm
  rw [outputs] at rows
  rw [len, inputs, Spend.keyHashCode_length f.size, ite_eq_right ne, outputs] at count live
  rw [Spend.keyHashCode, ite_eq_right ne, same] at live
  exact ⟨entry, t, origin, localCheck.trans test, pc, rows, count, live⟩

/-- Both examples reach the same output count with opposite
verdicts on the original checker operands. -/
theorem outputCountExamples :
    ExampleOutputCount signedAll true ∧ ExampleOutputCount invalidAll false :=
  ⟨countedOf signedAll_fields signedAll_accepts rfl (by decide +kernel) rfl rfl,
    countedOf invalidAll_fields invalidAll_rejects rfl (by decide +kernel) rfl all_preimages.1⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
