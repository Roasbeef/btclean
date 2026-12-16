import BtcLean.Impl.ISA.Spend.LegacyHashBadScalar
import BtcLean.Impl.ISA.Core.SecpStrictReadback

/-!
  # Four strict signatures that cannot pass ECDSA

  The ordered coins, key, digest and selected third input remain
  fixed across these examples. A failed verification still follows
  an actual successful strict framing check.

  Checked claims:
  * The all-zero, group-order and two oversized examples satisfy
    the spend hypotheses with a zero or overflowing scalar.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

set_option maxRecDepth 65536

open private sampleAll from BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-- The third input spends the selected coin with a parsed key,
strictly encoded but invalid scalars and the original signing digest. -/
def BadScalarFields (f : Fixture) : Prop :=
  (∃ b : Block, b.WeightWithinLimit ∧ f.tx ∈ b.txs.val) ∧
  allCoins.length = f.tx.body.inputs.val.length ∧ allCoins[2]? = some f.coin ∧
  keyParses f.key.data = true ∧ Der.isStrict f.signature.data.dropLast = true ∧
  f.signature.data.getLast? = some 1 ∧
  (∃ a b p q, StrictFields f.signature.data.dropLast a b p q ∧
    ¬(0 < natOfBytes a ∧ natOfBytes a < groupOrder ∧
      0 < natOfBytes b ∧ natOfBytes b < groupOrder)) ∧
  (Sighash.legacy (keyHashCode f.hash f.signature.data) f.tx 2 1).bytes = allDigest

private theorem badFields (f : Fixture)
    (weight : (sampleAll f).WeightWithinLimit)
    (ordered : allCoins.length = f.tx.body.inputs.val.length)
    (spent : allCoins[2]? = some f.coin) (key : keyParses f.key.data = true)
    (last : f.signature.data.getLast? = some 1) (ne : f.signature.data.length ≠ 20)
    (preimage : Sighash.legacyPreimage (payToPubKeyHashScript f.hash) f.tx.body 2 1 =
      allPreimage)
    {a b : List UInt8} {p q : Nat} (pair : StrictFields f.signature.data.dropLast a b p q)
    (bad : ¬(0 < natOfBytes a ∧ natOfBytes a < groupOrder ∧
      0 < natOfBytes b ∧ natOfBytes b < groupOrder)) : BadScalarFields f := by
  refine ⟨⟨sampleAll f, weight, .head _⟩, ordered, spent, key, pair.strict, last,
    ⟨a, b, p, q, pair, bad⟩, ?_⟩
  have different : f.signature.data ≠ f.hash := fun eq => ne (by rw [eq, f.size])
  have valid := (List.getElem?_eq_some_iff.mp f.selected).choose
  rw [keyHashCode, ite_eq_right different,
    Sighash.legacy_eq_digest _ _ valid (by intro h; contradiction), preimage, all_digest]

/-- The zero pair reaches the same ordinary digest with both
scalars equal to zero. -/
theorem zeroAll_fields : BadScalarFields zeroAll := by
  obtain ⟨size, pair⟩ := zeroAll_shape
  exact badFields zeroAll (by decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel) (by omega) badScalar_preimages.1 pair (by decide)

/-- A padded encoding of the group order reaches the same digest
with a first scalar just outside the valid interval. -/
theorem orderAll_fields : BadScalarFields orderAll := by
  obtain ⟨size, _, scalar, pair⟩ := orderAll_shape
  exact badFields orderAll (by decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel) (by omega) badScalar_preimages.2.1 pair
    (fun h => Nat.ne_of_lt h.2.1 scalar)

/-- An oversized first field reaches the same digest with the
first scalar above the group order. -/
theorem wideFirstAll_fields : BadScalarFields wideFirstAll := by
  obtain ⟨size, _, width, _, pair, _⟩ := wideAll_shapes
  exact badFields wideFirstAll (by decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel) (by omega) badScalar_preimages.2.2.1 pair
    (fun h => Nat.not_le.mpr h.2.1 (pair.left.long (by omega)))

/-- An oversized second field reaches the same digest with the
second scalar above the group order. -/
theorem wideSecondAll_fields : BadScalarFields wideSecondAll := by
  obtain ⟨_, size, width, _, _, pair⟩ := wideAll_shapes
  exact badFields wideSecondAll (by decide +kernel) rfl rfl (by decide +kernel)
    (by decide +kernel) (by omega) badScalar_preimages.2.2.2.1 pair
    (fun h => Nat.not_le.mpr h.2.2.2 (pair.right.long (by omega)))

end BtcLean.Impl.ISA.Spend.LegacyHashExample
