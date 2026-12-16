import BtcLean.Impl.ISA.Spend.LegacyHashShort

/-!
  # Both variable-width examples reach the ordinary digest

  The script code remains the complete locking script. Neither
  signature equals the 20-byte pushed key hash. The input index,
  ordered coins and method are unchanged.

  Checked claims:
  * Both new signatures satisfy the independent strict and lax parsers.
  * The full signing path gives the original 32 digest bytes in both cases.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

set_option maxRecDepth 65536

open private sampleAll from BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-- Each fixture supplies the selected coin, parsed key, strict DER
signature, method one, in-range significant bytes and full digest. -/
def ShortAllFields (f : Fixture) : Prop :=
  (∃ b : Block, b.WeightWithinLimit ∧ f.tx ∈ b.txs.val) ∧
  allCoins.length = f.tx.body.inputs.val.length ∧ allCoins[2]? = some f.coin ∧
  keyParses f.key.data = true ∧ signatureParses f.signature.data.dropLast = true ∧
  Der.isStrict f.signature.data.dropLast = true ∧ f.signature.data.getLast? = some 1 ∧
  (∃ a b p q, ShortPair f.signature.data.dropLast a b p q ∧
    natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder) ∧
  (Sighash.legacy (keyHashCode f.hash f.signature.data) f.tx 2 1).bytes = allDigest

private theorem fieldsOfShort (f : Fixture)
    (weight : (sampleAll f).WeightWithinLimit)
    (ordered : allCoins.length = f.tx.body.inputs.val.length)
    (spent : allCoins[2]? = some f.coin) (key : keyParses f.key.data = true)
    (strict : Der.isStrict f.signature.data.dropLast = true)
    (last : f.signature.data.getLast? = some 1) (ne : f.signature.data.length ≠ 20)
    (preimage : Sighash.legacyPreimage (payToPubKeyHashScript f.hash) f.tx.body 2 1 =
      allPreimage)
    {a b : List UInt8} {p q : Nat} (pair : ShortPair f.signature.data.dropLast a b p q)
    (lo : natOfBytes a < groupOrder) (hi : natOfBytes b < groupOrder) : ShortAllFields f := by
  refine ⟨⟨sampleAll f, weight, .head _⟩, ordered, spent, key, parsedShortFields pair lo hi,
    strict, last, ⟨a, b, p, q, pair, lo, hi⟩, ?_⟩
  have different : f.signature.data ≠ f.hash := fun eq => ne (by rw [eq, f.size])
  have valid := (List.getElem?_eq_some_iff.mp f.selected).choose
  rw [keyHashCode, ite_eq_right different,
    Sighash.legacy_eq_digest _ _ valid (by intro h; contradiction), preimage, all_digest]

/-- The signature with a sign byte is strict, parses into two
in-range scalars and uses the original digest. -/
theorem paddedAll_fields : ShortAllFields paddedAll := by
  obtain ⟨size, _, _, pair, _, _, _⟩ := paddedAll_shape
  exact fieldsOfShort paddedAll (by decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega) short_preimages.2.2.1
    pair (by decide +kernel) (by decide +kernel)

/-- The two single-byte scalars pass both parsers, and their
transaction has the same complete digest as the signed fixture. -/
theorem tinyAll_fields : ShortAllFields tinyAll := by
  obtain ⟨size, pair⟩ := tinyAll_shape
  exact fieldsOfShort tinyAll (by decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega) short_preimages.2.2.2.1
    pair (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.Spend.LegacyHashExample
