import BtcLean.Impl.ISA.Spend.LegacyHashParsedKey
import BtcLean.Impl.ISA.Spend.KeyHashCode

/-!
  # Two signatures over a full legacy transaction

  The third input spends a P2PKH output with the uncompressed
  generator as the key. Both signatures use SIGHASH_ALL. Changing
  the last scalar by one leaves the preimage and both parsers alone.

  Checked claims:
  * The two unlocking scripts differ at just one byte.
  * Both preimages have 172 bytes and the same committed script.
  * Both preimages give the same independently computed digest.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script
open private fixture from BtcLean.Impl.ISA.Spend.LegacyHashExample
open private generatorKey from BtcLean.Impl.ISA.Spend.LegacyHashParsedKey

set_option maxRecDepth 65536

-- The public test scalar and nonce are both one.
private def firstAll : Nat :=
  0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798

private def secondAll : Nat :=
  0x656b299f0a57a55f028478d75ccdc9626b8fbf14492813aa5c87866dde60f156

private def fullPush (second : Nat) (size : (Der.encode firstAll second).length = 70) :
    Fixture :=
  let body : List UInt8 := Der.encode firstAll second ++ [1]
  have len : body.length = 71 := by simp [body, size]
  fixture (71 :: (body ++ 65 :: generatorKey)) ⟨71, body⟩ ⟨65, generatorKey⟩
    (by rw [List.length_cons, List.length_append, len]; decide +kernel)
    (.cons (rest := 65 :: generatorKey) (by
      have take := List.take_left' (l₂ := 65 :: generatorKey) len
      have drop := List.drop_left' (l₂ := 65 :: generatorKey) len
      simp [Token.read, Token.directPushLength, Token.lengthFieldSize,
        Serialize.decodeBitVecLE, take, drop, len])
      (by change 0 < body.length; omega) (by change body.length ≤ 520; omega)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    (keyShape_of_parse (parseSec1_serializeUncompressed Point.generator_onCurve))

/-- The first signature signs every input commitment and the full output list. -/
def signedAll : Fixture := fullPush secondAll (by decide +kernel)

/-- This signature differs from the first only in the final byte of the second scalar. -/
def invalidAll : Fixture := fullPush (secondAll + 1) (by decide +kernel)

/-- Both transactions spend the same three coins in the same order. -/
def allCoins : List Coin := PositiveExample.coins.tail ++ [signedAll.coin]

/-- Serialize all inputs and outputs of the example with the reached locking script. -/
def allPreimage : List UInt8 :=
  Sighash.legacyPreimage (payToPubKeyHashScript signedAll.hash) signedAll.tx.body 2 1

/-- The exact bytes of the double SHA-256 digest of the example. -/
def allDigest : List UInt8 :=
  [235, 172, 195, 32, 16, 122, 233, 178, 172, 228, 22, 65, 142, 70, 190, 90,
    35, 162, 159, 31, 202, 162, 139, 12, 194, 103, 99, 159, 151, 159, 26, 255]

/-- Byte 70 of the unlocking script changes from 0x56 to 0x57.
Every earlier and later byte agrees, including the signing method. -/
theorem all_scripts :
    let a := signedAll.input.scriptSig.code.val
    let b := invalidAll.input.scriptSig.code.val
    a.take 70 = b.take 70 ∧ a[70]? = some 0x56 ∧ b[70]? = some 0x57 ∧ a.drop 71 = b.drop 71 := by
  decide +kernel

/-- Both signing preimages coincide although the unlocking signatures differ. -/
theorem all_preimages :
    Sighash.legacyPreimage (payToPubKeyHashScript invalidAll.hash) invalidAll.tx.body 2 1 =
      allPreimage ∧ signedAll.signature.data ≠ invalidAll.signature.data ∧
    signedAll.coin = invalidAll.coin ∧ allPreimage.length = 172 := by
  exact ⟨rfl, by decide +kernel, rfl, by decide +kernel⟩

/-- Double SHA-256 of the complete signing preimage has the specified 32 bytes. -/
theorem all_digest : (Sighash.digest allPreimage).bytes = allDigest := by
  decide +kernel

end BtcLean.Impl.ISA.Spend.LegacyHashExample
