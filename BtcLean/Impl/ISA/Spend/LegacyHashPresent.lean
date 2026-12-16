import BtcLean.Impl.ISA.Spend.LegacyHashNone

/-!
  # An in-range SINGLE signing example at input two

  Four outputs ensure that counting the full vector would differ.
  Replacing the first two outputs with blanks exercises the repeated
  path. The third output carries a nonempty script and a 64-bit value.
  Only the signing bytes are at issue.

  Checked claims:
  * Input two belongs to a weighted transaction with four outputs.
  * Its signing body has two blanks, one original output and no fourth row.
  * The complete independent signing preimage has 190 bytes.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open private fixture compressed from BtcLean.Impl.ISA.Spend.LegacyHashExample
open BtcLean.Script.Sighash BtcLean.Serialize

/-- The input and coin use the one-byte method three with the same compressed key. -/
def presentSource : Fixture :=
  fixture (1 :: 3 :: 33 :: compressed) ⟨1, [3]⟩ ⟨33, compressed⟩ (by decide)
    (.cons (rest := 33 :: compressed) (by decide +kernel) (by decide) (by decide)
      (.cons (rest := []) (by decide +kernel) (by decide) (by decide) .nil)) (by rfl)

/-- The third original output has a distinct eight-byte amount. -/
def presentOutput : TxOut := ⟨0x0123456789abcdef, PositiveExample.locking⟩

/-- Keep the three inputs and use four distinct output amounts. -/
def present : Tx :=
  .legacy { presentSource.tx.body with
    outputs := ⟨[⟨1, PositiveExample.locking⟩, ⟨2, PositiveExample.locking⟩, presentOutput,
      ⟨4, PositiveExample.locking⟩], by decide⟩ } (by intro empty; cases empty)

private def samplePresent : Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[present], by change 1 < 2 ^ 64; decide⟩⟩

/-- The measured third input and method byte belong to a weighted
four-output transaction and have a corresponding output. -/
theorem present_fields :
    (∃ b : Block, b.WeightWithinLimit ∧ present ∈ b.txs.val) ∧
    present.body.inputs.val[2]? = some presentSource.input ∧
    presentSource.signature.data = [3] ∧ present.body.inputs.val.length = 3 ∧
    present.body.outputs.val.length = 4 ∧ present.body.outputs.val[2]? = some presentOutput :=
  ⟨⟨samplePresent, by decide +kernel, .head _⟩, presentSource.selected, rfl, rfl, rfl, rfl⟩

/-- The two earlier sequences are zero, and two blank outputs
precede the selected one with the fourth output omitted. -/
theorem present_body :
    let code := LegacyInputs.keyHashScript presentSource.hash presentSource.signature.data
      presentSource.size
    let changed := LegacySigning.modified present.body 2 code 3
    changed.inputs.val.map TxIn.sequence = [0, 0, 0xffffffff] ∧
      changed.outputs.val = [blankOutput, blankOutput, presentOutput] := ⟨rfl, rfl⟩

/-- The 153-byte input prefix is followed by the complete 29-byte
counted output vector, lock time and signing method. -/
theorem present_message :
    let code := keyHashCode presentSource.hash presentSource.signature.data
    let bytes := legacyPreimage code present.body 2 3
    bytes.length = 190 ∧
      bytes.drop 153 = [3] ++ Codec.encode blankOutput ++ Codec.encode blankOutput ++
        Codec.encode presentOutput ++ [0, 0, 0, 0, 3, 0, 0, 0] := by
  intro code bytes
  let prefixBytes := legacyInputs code (inputCommitments present.body) 2 3
  have inputs : prefixBytes.length = 149 := by
    have first := noOutputs_message.1
    have ne : presentSource.signature.data ≠ presentSource.hash := fun eq => by
      have n := congrArg List.length eq
      rw [present_fields.2.2.1, presentSource.size] at n
      exact (by decide : 1 ≠ 20) n
    have other : noOutputs.signature.data ≠ noOutputs.hash := fun eq => by
      have n := congrArg List.length eq
      rw [noOutputs_fields.2.1, noOutputs.size] at n
      exact (by decide : 1 ≠ 20) n
    unfold prefixBytes code keyHashCode
    rw [ite_eq_right ne]
    rw [keyHashCode, ite_eq_right other] at first
    exact first
  let tail : List UInt8 := [3] ++ Codec.encode blankOutput ++ Codec.encode blankOutput ++
    Codec.encode presentOutput ++ [0, 0, 0, 0, 3, 0, 0, 0]
  have split : bytes = [1, 0, 0, 0] ++ prefixBytes ++ tail := by
    unfold bytes legacyPreimage
    simp only [List.append_assoc]
    rfl
  rw [split, List.length_append, List.length_append, inputs,
    show 153 = ([1, 0, 0, 0] ++ prefixBytes : List UInt8).length by
      rw [List.length_append, inputs]; rfl, List.drop_left]
  exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
