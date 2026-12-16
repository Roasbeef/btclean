import BtcLean.Impl.ISA.Spend.LegacyHashAllFields
import BtcLean.Impl.ISA.Core.SecpStrictFields

/-!
  # Strict INTEGER boundaries on one SIGHASH_ALL transaction

  All four transactions spend the same coin at index two. Each
  signature is strict DER with method one. The scalar values exercise
  zero, the group order, and an oversized first or second field.

  Checked claims:
  * Both zero fields have a single zero byte and no significant bytes.
  * The group order needs one sign byte. Each oversized field has
    33 significant bytes and no sign byte.
  * All four transactions have the original 172-byte signing preimage.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

set_option maxRecDepth 65536

open private fixture from BtcLean.Impl.ISA.Spend.LegacyHashExample
open private generatorKey from BtcLean.Impl.ISA.Spend.LegacyHashParsedKey

private def scalarFixture (body : List UInt8) (n : UInt8)
    (size : body.length = n.toNat) (small : 0 < n.toNat ∧ n.toNat ≤ 75)
    (parse : Token.read n (body ++ 65 :: generatorKey) = some (⟨n, body⟩, 65 :: generatorKey)) :
    Fixture :=
  fixture (n :: (body ++ 65 :: generatorKey)) ⟨n, body⟩ ⟨65, generatorKey⟩
    (by rw [List.length_cons, List.length_append, size, List.length_cons,
          show generatorKey.length = 65 by decide +kernel]
        omega)
    (.cons (rest := 65 :: generatorKey) parse (size.symm ▸ small.1)
      (by change body.length ≤ 520; omega)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    (keyShape_of_parse (parseSec1_serializeUncompressed Point.generator_onCurve))

/-- Both strict INTEGERs consist of exactly one zero byte. -/
def zeroAll : Fixture :=
  scalarFixture (Der.encode 0 0 ++ [1]) 9
    (by decide +kernel) (by decide) (by decide +kernel)

/-- A sign byte precedes the 32 significant bytes of the group order. -/
def orderAll : Fixture :=
  scalarFixture (Der.encode groupOrder 1 ++ [1]) 41
    (by decide +kernel) (by decide) (by decide +kernel)

/-- The first INTEGER has 33 significant bytes and no sign byte. -/
def wideFirstAll : Fixture :=
  scalarFixture (Der.encode (2 ^ 256) 1 ++ [1]) 41
    (by decide +kernel) (by decide) (by decide +kernel)

/-- The second INTEGER has 33 significant bytes and no sign byte. -/
def wideSecondAll : Fixture :=
  scalarFixture (Der.encode 1 (2 ^ 256) ++ [1]) 41
    (by decide +kernel) (by decide) (by decide +kernel)

/-- Both zeros have one sign byte and no significant bytes. -/
theorem zeroAll_shape :
    zeroAll.signature.data.length = 9 ∧
      StrictFields zeroAll.signature.data.dropLast [] [] 1 1 := by
  refine ⟨?_, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩⟩ <;> decide +kernel

/-- The first INTEGER is the 32-byte order with a single sign byte.
The second INTEGER is the one-byte value one. -/
theorem orderAll_shape :
    let a := Der.minimalBytesOfNat groupOrder
    orderAll.signature.data.length = 41 ∧ a.length = 32 ∧ natOfBytes a = groupOrder ∧
      StrictFields orderAll.signature.data.dropLast a [1] 1 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩⟩ <;> decide +kernel

/-- Each 33-byte significant value has no leading sign byte and
equals two to the power 256. The other value is one. -/
theorem wideAll_shapes :
    let a := 1 :: List.replicate 32 (0 : UInt8)
    wideFirstAll.signature.data.length = 41 ∧ wideSecondAll.signature.data.length = 41 ∧
    a.length = 33 ∧ natOfBytes a = 2 ^ 256 ∧
      StrictFields wideFirstAll.signature.data.dropLast a [1] 0 0 ∧
      StrictFields wideSecondAll.signature.data.dropLast [1] a 0 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩,
    ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩⟩ <;> decide +kernel

/-- The four malformed scalar pairs retain the exact earlier
172-byte SIGHASH_ALL message in the independent specification. -/
theorem badScalar_preimages :
    Sighash.legacyPreimage (payToPubKeyHashScript zeroAll.hash) zeroAll.tx.body 2 1 =
      allPreimage ∧
    Sighash.legacyPreimage (payToPubKeyHashScript orderAll.hash) orderAll.tx.body 2 1 =
      allPreimage ∧
    Sighash.legacyPreimage (payToPubKeyHashScript wideFirstAll.hash) wideFirstAll.tx.body 2 1 =
      allPreimage ∧
    Sighash.legacyPreimage (payToPubKeyHashScript wideSecondAll.hash) wideSecondAll.tx.body 2 1 =
      allPreimage ∧ allPreimage.length = 172 :=
  ⟨rfl, rfl, rfl, rfl, all_preimages.2.2.2⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
