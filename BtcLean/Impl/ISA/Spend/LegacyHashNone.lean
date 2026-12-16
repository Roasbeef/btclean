import BtcLean.Impl.ISA.Spend.LegacyHashAllFields
import BtcLean.Impl.ISA.Spend.LegacySigning

/-!
  # A three-input SIGHASH_NONE example for both signing writers

  Start with three maximal sequences and a single real output.
  The selected last input carries the method alone before the key.
  This exercises the signing bytes without requiring a valid signature.

  Checked claims:
  * The selected transaction belongs to a weighted block.
  * Only the selected sequence remains maximal.
  * The output count becomes zero and the full preimage has 162 bytes.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open private fixture compressed from BtcLean.Impl.ISA.Spend.LegacyHashExample
open private sampleAll from BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-- The selected third input carries the single method byte two. -/
def noOutputs : Fixture :=
  fixture (1 :: 2 :: 33 :: compressed) ⟨1, [2]⟩ ⟨33, compressed⟩ (by decide)
    (.cons (rest := 33 :: compressed) (by decide +kernel) (by decide) (by decide)
      (.cons (rest := []) (by decide +kernel) (by decide) (by decide) .nil)) (by rfl)

/-- The weighted transaction uses method two at index two with
three maximal sequences and one output. -/
theorem noOutputs_fields :
    (∃ b : Block, b.WeightWithinLimit ∧ noOutputs.tx ∈ b.txs.val) ∧
    noOutputs.signature.data = [2] ∧ noOutputs.tx.body.inputs.val.length = 3 ∧
    noOutputs.tx.body.inputs.val.map TxIn.sequence = [0xffffffff, 0xffffffff, 0xffffffff] ∧
    noOutputs.tx.body.outputs.val.length = 1 :=
  ⟨⟨sampleAll noOutputs, by decide +kernel, .head _⟩, rfl, rfl, rfl, rfl⟩

/-- The independent signing body drops the actual output and
clears both earlier sequences while retaining the last one. -/
theorem noOutputs_body :
    let code := LegacyInputs.keyHashScript noOutputs.hash noOutputs.signature.data noOutputs.size
    let changed := LegacySigning.modified noOutputs.tx.body 2 code 2
    changed.inputs.val.map TxIn.sequence = [0, 0, 0xffffffff] ∧
      changed.outputs.val = [] := ⟨rfl, rfl⟩

/-- The signing message contains 153 bytes through the last input,
a zero output count, the four-byte lock time and the full method. -/
theorem noOutputs_message :
    let code := keyHashCode noOutputs.hash noOutputs.signature.data
    let prefixBytes := Script.Sighash.legacyInputs code
      (Script.Sighash.inputCommitments noOutputs.tx.body) 2 2
    let bytes := Script.Sighash.legacyPreimage code noOutputs.tx.body 2 2
    prefixBytes.length = 149 ∧ bytes.length = 162 ∧
      bytes.drop 153 = [0, 0, 0, 0, 0, 2, 0, 0, 0] := by
  intro code prefixBytes bytes
  have ne : noOutputs.signature.data ≠ noOutputs.hash := fun eq => by
    have n := congrArg List.length eq
    rw [noOutputs_fields.2.1, noOutputs.size] at n
    contradiction
  have len : code.length = 25 := by
    rw [show code = keyHashCode noOutputs.hash noOutputs.signature.data from rfl,
      keyHashCode_length noOutputs.size, ite_eq_right ne]
  have inputs : prefixBytes.length = 149 := by
    let pairs : List (OutPoint × UInt32) := Script.Sighash.inputCommitments noOutputs.tx.body
    let arg : OutPoint × UInt32 := (noOutputs.input.prevout, noOutputs.input.sequence)
    let early := (pairs.take 2).flatMap (Script.Sighash.serializeLegacyInput code true false)
    change ([3] ++ (early ++ (Script.Sighash.serializeLegacyInput code true true arg ++ [])) :
      List UInt8).length = 149
    have unchanged := keyHashCode_separators (sig := noOutputs.signature.data) noOutputs.size
    change Script.Sighash.countCodeSeparators code = 0 ∧
      Script.Sighash.removeCodeSeparators code = code at unchanged
    rw [Script.Sighash.serializeLegacyInput, ite_eq_left rfl,
      Script.Sighash.serializeLegacyScriptCode, unchanged.1, unchanged.2, Nat.sub_zero]
    simp only [List.length_append, len]
    rfl
  have split : bytes = [1, 0, 0, 0] ++ prefixBytes ++ [0, 0, 0, 0, 0, 2, 0, 0, 0] := by
    unfold bytes Script.Sighash.legacyPreimage
    simp only [List.append_assoc]
    rfl
  rw [split, List.length_append, List.length_append, inputs,
    show 153 = ([1, 0, 0, 0] ++ prefixBytes : List UInt8).length by
      rw [List.length_append, inputs]; rfl, List.drop_left]
  exact ⟨rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
