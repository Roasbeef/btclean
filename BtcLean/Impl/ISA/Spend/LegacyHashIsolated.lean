import BtcLean.Impl.ISA.Spend.LegacyHashPresent
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # A strict zero scalar under ANYONECANPAY and present SINGLE

  Input two signs output two after two blank amounts. The strict
  signature uses R = 0 and S = 1. Its encoding is valid even though
  the first scalar fails the independent range check.

  Checked claims:
  * A weighted transaction has a parsed generator key and method 0x83.
  * The signed body has one input, two blanks and the selected third output.
  * The 108-byte message ends with the full four-byte method.
  * The independent signature check rejects the original input.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script Sighash
open private fixture from BtcLean.Impl.ISA.Spend.LegacyHashExample
open private generatorKey from BtcLean.Impl.ISA.Spend.LegacyHashParsedKey

set_option maxRecDepth 65536

/-- A strict signature with a zero first scalar precedes the uncompressed generator key. -/
def zeroIsolatedSource : Fixture :=
  let body := Der.encode 0 1 ++ [0x83]
  fixture (9 :: (body ++ 65 :: generatorKey)) ⟨9, body⟩ ⟨65, generatorKey⟩
    (by decide +kernel)
    (.cons (rest := 65 :: generatorKey) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    (keyShape_of_parse (parseSec1_serializeUncompressed Point.generator_onCurve))

/-- Four distinct outputs retain a later row that the signing rule must exclude. -/
def zeroIsolated : Tx :=
  .legacy { zeroIsolatedSource.tx.body with outputs := present.body.outputs }
    (by intro empty; cases empty)

/-- Coin two contains the selected script and matches the two original unlocking pushes. -/
def zeroIsolatedCoins : List Coin :=
  [zeroIsolatedSource.coin, zeroIsolatedSource.coin, zeroIsolatedSource.coin]

private def sample : Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[zeroIsolated], by change 1 < 2 ^ 64; decide⟩⟩

/-- The weighted transaction selects the third input. Both encoded
integers are strict, but the scalar parser rejects the zero. -/
theorem zeroIsolated_fields :
    let f := zeroIsolatedSource
    (∃ b : Block, b.WeightWithinLimit ∧ zeroIsolated ∈ b.txs.val) ∧
    zeroIsolated.body.inputs.val[2]? = some f.input ∧
    zeroIsolatedCoins.length = zeroIsolated.body.inputs.val.length ∧
    zeroIsolatedCoins[2]? = some f.coin ∧
    keyParses f.key.data = true ∧ Der.isStrict f.signature.data.dropLast = true ∧
    signatureParses f.signature.data.dropLast = false ∧ f.signature.data.getLast? = some 0x83 ∧
    zeroIsolated.body.outputs.val.length = 4 ∧
    ¬(isSingle (0x83 : UInt8).toUInt32 ∧ zeroIsolated.body.outputs.val.length ≤ 2) := by
  refine ⟨⟨sample, by decide +kernel, .head _⟩, zeroIsolatedSource.selected, rfl, rfl, ?_,
    ?_, ?_, ?_, rfl, ?_⟩ <;> decide +kernel

/-- The isolated input retains its original outpoint and sequence.
Two blanks precede the selected output, and the fourth is absent. -/
theorem zeroIsolated_body :
    let f := zeroIsolatedSource
    let code := LegacyInputs.keyHashScript f.hash f.signature.data f.size
    let changed := LegacySigning.modified zeroIsolated.body 2 code 0x83
    changed.inputs.val = [{ f.input with scriptSig := code }] ∧
    changed.outputs.val = [blankOutput, blankOutput, presentOutput] := ⟨rfl, rfl⟩

/-- The 108-byte preimage ends with lock time zero and the full
little-endian method, including the input-selection bit. -/
theorem zeroIsolated_message :
    let f := zeroIsolatedSource
    let bytes := legacyPreimage (keyHashCode f.hash f.signature.data) zeroIsolated.body 2 0x83
    bytes.length = 108 ∧ bytes.drop 100 = [0, 0, 0, 0, 0x83, 0, 0, 0] := by
  intro f bytes
  let code := keyHashCode f.hash f.signature.data
  let arg : OutPoint × UInt32 := (f.input.prevout, f.input.sequence)
  let prior := [1, 0, 0, 0] ++ ([1] ++ serializeLegacyInput code true true arg) ++
    legacyOutputs zeroIsolated.body.outputs 2 0x83
  have ne : f.signature.data ≠ f.hash := fun eq => by
    have n : f.signature.data.length = 9 := by decide +kernel
    rw [eq, f.size] at n
    contradiction
  have len : code.length = 25 := by
    rw [show code = keyHashCode f.hash f.signature.data from rfl,
      keyHashCode_length f.size, ite_eq_right ne]
  have unchanged := keyHashCode_separators (sig := f.signature.data) f.size
  change countCodeSeparators code = 0 ∧ removeCodeSeparators code = code at unchanged
  have atEnd : prior.length = 100 := by
    unfold prior
    rw [serializeLegacyInput, ite_eq_left rfl, serializeLegacyScriptCode, unchanged.1,
      unchanged.2, Nat.sub_zero]
    simp only [List.length_append, len]
    rfl
  have split : bytes = prior ++ [0, 0, 0, 0, 0x83, 0, 0, 0] := by
    unfold bytes legacyPreimage
    rw [List.append_assoc]
    rfl
  rw [split, List.length_append, atEnd, ← atEnd, List.drop_left, atEnd]
  exact ⟨rfl, rfl⟩

/-- The original selected spend fails the independent check with all flags clear. -/
theorem zeroIsolated_rejects : scriptCheck .none zeroIsolatedCoins 2 zeroIsolated = false := by
  obtain ⟨_, selected, ordered, spent, _, _, bad, _⟩ := zeroIsolated_fields
  exact scriptCheck_failedParse ordered selected spent zeroIsolatedSource.seq
    zeroIsolatedSource.pk zeroIsolatedSource.size (.inr bad)

end BtcLean.Impl.ISA.Spend.LegacyHashExample
