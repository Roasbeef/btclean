import BtcLean.Impl.ISA.Spend.LegacyHashAllFields
import BtcLean.Impl.ISA.Spend.KeyHashShortFields

/-!
  # Scalar widths at both ends of the SIGHASH_ALL examples

  The high-S partner of the earlier signature needs a sign byte.
  The second example has two one-byte INTEGERs. Both use the same
  generator, coin and signing method.

  Checked claims:
  * The padded signature has 72 bytes including its method.
  * Both significant parts of the nine-byte signature are exactly one byte.
  * Both transactions use the same full signing preimage.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

set_option maxRecDepth 65536

open private fixture from BtcLean.Impl.ISA.Spend.LegacyHashExample
open private generatorKey from BtcLean.Impl.ISA.Spend.LegacyHashParsedKey
open private firstAll secondAll from BtcLean.Impl.ISA.Spend.LegacyHashAll

/-- Negating the second scalar in the group order requires a leading
zero to keep its 32 significant bytes positive in DER. -/
def paddedAll : Fixture :=
  let body := Der.encode firstAll (groupOrder - secondAll) ++ [1]
  fixture (72 :: (body ++ 65 :: generatorKey)) ⟨72, body⟩ ⟨65, generatorKey⟩
    (by decide +kernel)
    (.cons (rest := 65 :: generatorKey) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    (keyShape_of_parse (parseSec1_serializeUncompressed Point.generator_onCurve))

/-- Both scalars of this strict but incorrect signature are one. -/
def tinyAll : Fixture :=
  let body := Der.encode 1 1 ++ [1]
  fixture (9 :: (body ++ 65 :: generatorKey)) ⟨9, body⟩ ⟨65, generatorKey⟩
    (by decide +kernel)
    (.cons (rest := 65 :: generatorKey) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    (keyShape_of_parse (parseSec1_serializeUncompressed Point.generator_onCurve))

/-- The high-S signature consists of a 32-byte INTEGER and a
33-byte INTEGER whose first byte is zero, followed by method one. -/
theorem paddedAll_shape :
    let body := paddedAll.signature.data.dropLast
    let a := (body.drop 4).take 32
    let b := body.drop 39
    paddedAll.signature.data.length = 72 ∧ a.length = 32 ∧ b.length = 32 ∧
      ShortPair body a b 0 1 ∧ natOfBytes a = firstAll ∧ natOfBytes b = groupOrder - secondAll ∧
        groupOrder / 2 < natOfBytes b := by
  dsimp only
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The nine-byte signature has two one-byte fields with no sign bytes. -/
theorem tinyAll_shape :
    tinyAll.signature.data.length = 9 ∧ ShortPair tinyAll.signature.data.dropLast [1] [1] 0 0 := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide +kernel

/-- The two new inputs spend the same coin and commit to the same
172 bytes as the original signature despite their different lengths. -/
theorem short_preimages :
    paddedAll.coin = tinyAll.coin ∧ tinyAll.coin = signedAll.coin ∧
    Sighash.legacyPreimage (payToPubKeyHashScript paddedAll.hash) paddedAll.tx.body 2 1 =
      allPreimage ∧
    Sighash.legacyPreimage (payToPubKeyHashScript tinyAll.hash) tinyAll.tx.body 2 1 =
      allPreimage ∧ allPreimage.length = 172 :=
  ⟨rfl, rfl, rfl, rfl, all_preimages.2.2.2⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
