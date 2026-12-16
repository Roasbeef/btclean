import BtcLean.Impl.ISA.Spend.LegacyHashAll
import BtcLean.Impl.ISA.Spend.KeyHashParsedPair

/-!
  # The ordinary P2PKH examples meet the signing conditions

  The selected input, spent output and full signing preimage agree
  across both signatures. Neither signature can remove the shorter
  locking script.

  Checked claims:
  * The two transactions fit in weighted blocks with ordered coins.
  * Both keys and signatures parse. Each signature uses SIGHASH_ALL.
  * Both independent legacy digests commit to the same preimage.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

set_option maxRecDepth 65536

/-- The example has a weighted transaction, a matching coin, a
parsed public key and strict signature, full-width scalars, method one
and the computed digest of its own signing script. -/
def AllFields (f : Fixture) : Prop :=
  (∃ b : Block, b.WeightWithinLimit ∧ f.tx ∈ b.txs.val) ∧
  allCoins.length = f.tx.body.inputs.val.length ∧ allCoins[2]? = some f.coin ∧
  keyParses f.key.data = true ∧ signatureParses f.signature.data.dropLast = true ∧
  Der.isStrict f.signature.data.dropLast = true ∧ f.signature.data.getLast? = some 1 ∧
  (∃ a b, Pair32 f.signature.data.dropLast a b ∧ a.head? ≠ some 0 ∧ b.head? ≠ some 0 ∧
    natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder) ∧
  (Sighash.legacy (keyHashCode f.hash f.signature.data) f.tx 2 1).bytes = allDigest

private theorem fullDigest {f : Fixture} (valid : 2 < f.tx.body.inputs.val.length)
    (bound : f.signature.data.length = 71)
    (preimage : Sighash.legacyPreimage (payToPubKeyHashScript f.hash) f.tx.body 2 1 =
      allPreimage) :
    (Sighash.legacy (keyHashCode f.hash f.signature.data) f.tx 2 1).bytes = allDigest := by
  have ne : f.signature.data ≠ f.hash := fun h => by
    rw [h, f.size] at bound
    contradiction
  rw [keyHashCode, ite_eq_right ne, Sighash.legacy_eq_digest _ _ valid (by intro h; contradiction),
    preimage, all_digest]

private def sampleAll (f : Fixture) : Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[f.tx], by change 1 < 2 ^ 64; decide⟩⟩

private theorem fieldsOfPair (f : Fixture)
    (weight : (sampleAll f).WeightWithinLimit)
    (ordered : allCoins.length = f.tx.body.inputs.val.length)
    (spent : allCoins[2]? = some f.coin) (key : keyParses f.key.data = true)
    (strict : Der.isStrict f.signature.data.dropLast = true)
    (last : f.signature.data.getLast? = some 1) (bound : f.signature.data.length = 71)
    (preimage : Sighash.legacyPreimage (payToPubKeyHashScript f.hash) f.tx.body 2 1 =
      allPreimage)
    {a b : List UInt8} (pair : Pair32 f.signature.data.dropLast a b)
    (first : a.head? ≠ some 0) (second : b.head? ≠ some 0)
    (lo : natOfBytes a < groupOrder) (hi : natOfBytes b < groupOrder) : AllFields f :=
  ⟨⟨sampleAll f, weight, .head _⟩, ordered, spent, key, parsedFields pair first second lo hi,
    strict, last, ⟨a, b, pair, first, second, lo, hi⟩,
    fullDigest (List.getElem?_eq_some_iff.mp f.selected).choose bound preimage⟩

/-- The positive transaction and its signature meet every ordinary
signing condition, including the exact independently computed digest. -/
theorem signedAll_fields : AllFields signedAll := by
  let body := signedAll.signature.data.dropLast
  apply fieldsOfPair signedAll (a := (body.drop 4).take 32) (b := body.drop 38)
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl
  all_goals dsimp only [body, Pair32]; decide +kernel

/-- Changing the second scalar leaves the negative transaction
inside the same signing domain with the same computed digest. -/
theorem invalidAll_fields : AllFields invalidAll := by
  let body := invalidAll.signature.data.dropLast
  apply fieldsOfPair invalidAll (a := (body.drop 4).take 32) (b := body.drop 38)
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) all_preimages.1
  all_goals dsimp only [body, Pair32]; decide +kernel

end BtcLean.Impl.ISA.Spend.LegacyHashExample
