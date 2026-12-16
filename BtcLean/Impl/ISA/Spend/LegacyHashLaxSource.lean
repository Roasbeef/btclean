import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict
import BtcLean.Impl.ISA.Spend.LegacyHashParsedSignature

/-!
  # Maximum-length P2PKH signatures with lax encoding

  The first push fills the 520-byte element. The three length
  fields in a long pair each skip or read 127 further bytes.
  The selected key, coins and outputs stay fixed.

  Checked claims:
  * The two long signatures preserve the scalars used by the signed examples.
  * Overflow and a malformed length have distinct parse results.
  * The ALL message is unchanged.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

open private fixture from BtcLean.Impl.ISA.Spend.LegacyHashExample
open private generatorKey from BtcLean.Impl.ISA.Spend.LegacyHashParsedKey
open private firstAll secondAll from BtcLean.Impl.ISA.Spend.LegacyHashAll

private def wideInput (body : List UInt8) (method : UInt8) (size : body.length = 519) :
    Fixture :=
  let payload := body ++ [method]
  have bytes : payload.length = 520 := by simp [payload, size]
  fixture (77 :: 8 :: 2 :: (payload ++ 65 :: generatorKey))
    ⟨77, payload⟩ ⟨65, generatorKey⟩
    (by simp only [List.length_cons, List.length_append, bytes]
        have : generatorKey.length = 65 := by decide +kernel
        omega)
    (.cons (rest := 65 :: generatorKey) (by
      have take := List.take_left' (l₂ := 65 :: generatorKey) bytes
      have drop := List.drop_left' (l₂ := 65 :: generatorKey) bytes
      simp [Token.read, Token.directPushLength, Token.lengthFieldSize, Serialize.decodeBitVecLE,
        Serialize.decodeByte, take, drop, bytes])
      (by change 0 < payload.length; omega) (by change payload.length ≤ 520; omega)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    (keyShape_of_parse (parseSec1_serializeUncompressed Point.generator_onCurve))

private def longInteger (x : Nat) : List UInt8 :=
  [2, 255] ++ List.replicate 126 0 ++ [64] ++ bytesOfNat 64 x

private def longPair (x y : Nat) : List UInt8 :=
  [48, 255] ++ List.replicate 127 0xaa ++ longInteger x ++ longInteger y ++ [0, 1, 2, 3]

private theorem longPair_size (x y : Nat) : (longPair x y).length = 519 := by
  simp [longPair, longInteger]

/-- The original two ALL scalars have long lengths and extra leading zeros.
Four trailing bytes follow the second INTEGER before the method byte. -/
def laxAll : Fixture :=
  wideInput (longPair firstAll secondAll) 1 (longPair_size ..)

/-- The same permissive encoding carries the generator signature
for SINGLE with no output at index two. -/
def laxSingle : Fixture :=
  wideInput (longPair firstAll (firstAll + 2 ^ 248)) 0x83 (longPair_size ..)

/-- A first scalar equal to the group order clears both compact
fields even when encoded in an otherwise valid long pair. -/
def laxOrder : Fixture :=
  wideInput (longPair groupOrder secondAll) 1 (longPair_size ..)

/-- The first INTEGER has four significant length digits. The
remaining bytes fill the original push up to the method byte. -/
def laxMalformed : Fixture :=
  wideInput ([48, 0, 2, 132, 1, 0, 0, 0] ++ List.replicate 511 0) 0x83 (by decide +kernel)

/-- The long signature bodies preserve the original two valid
scalar pairs, reset the overflow pair and reject the malformed length. -/
theorem lax_parses :
    Der.parseLax laxAll.signature.data.dropLast =
        Der.parseLax signedAll.signature.data.dropLast ∧
    Der.parseLax laxSingle.signature.data.dropLast =
        Der.parseLax signedSingle.signature.data.dropLast ∧
    Der.parseLax laxOrder.signature.data.dropLast = some (0, 0) ∧
    Der.parseLax laxMalformed.signature.data.dropLast = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The signing preimage for ALL stays fixed when only the
signature encoding in the selected input changes. -/
theorem laxAll_preimage :
    Sighash.legacyPreimage (payToPubKeyHashScript laxAll.hash) laxAll.tx.body 2 1 =
      allPreimage := by
  rfl

end BtcLean.Impl.ISA.Spend.LegacyHashExample
