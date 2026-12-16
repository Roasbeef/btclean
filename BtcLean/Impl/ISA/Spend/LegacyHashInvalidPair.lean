import BtcLean.Impl.ISA.Spend.LegacyHashSignedPair

/-!
  # A rejected P2PKH input with two successful parses

  The generator key matches the spent output. Both strict DER fields
  equal the integer represented by the legacy ONE digest. This makes
  both verification multipliers one, but twice the generator does
  not have the required x coordinate.

  Checked claims:
  * The selected transaction fits the block weight bound.
  * The key and both nonzero, full-width signature fields parse.
  * Both ECDSA and the independent Script rule reject this input.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse
open private fixture from BtcLean.Impl.ISA.Spend.LegacyHashExample
open private generatorKey from BtcLean.Impl.ISA.Spend.LegacyHashParsedKey

set_option maxRecDepth 32768

private def component : Nat := 2 ^ 248
private def wrong : List UInt8 := Der.encode component component ++ [0x83]

/-- Both signature fields are full-width and in range. The public key
and the final method byte are the same as in the accepted example. -/
def invalidSingle : Fixture :=
  fixture (71 :: (wrong ++ 65 :: generatorKey)) ⟨71, wrong⟩ ⟨65, generatorKey⟩
    (by decide +kernel)
    (.cons (rest := 65 :: generatorKey) (by decide +kernel) (by decide) (by decide +kernel)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    (keyShape_of_parse (parseSec1_serializeUncompressed Point.generator_onCurve))

/-- The spent coins in transaction order include this commitment at index two. -/
def invalidCoins : List Coin := PositiveExample.coins.tail ++ [invalidSingle.coin]

/-- The selected input belongs to a transaction within the weight bound. -/
theorem invalidSingle_member :
    ∃ b : Block, b.WeightWithinLimit ∧ invalidSingle.tx ∈ b.txs.val :=
  ⟨⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[invalidSingle.tx], by decide⟩⟩, by decide +kernel, .head _⟩

/-- Both parsers succeed on this strict encoding and the method selects
a missing output with the same commitment as the accepted input. -/
theorem invalidSingle_fields :
    (keyParses invalidSingle.key.data = true ∧
      signatureParses invalidSingle.signature.data.dropLast = true) ∧
    invalidSingle.signature.data.getLast? = some 0x83 ∧ Sighash.isSingle 0x83 ∧
    invalidSingle.tx.body.outputs.val.length ≤ 2 ∧
    Der.isStrict invalidSingle.signature.data.dropLast = true ∧
    invalidSingle.hash = signedSingle.hash := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩ <;> decide +kernel

/-- Both scalars occupy 32 bytes, have nonzero heads and are in range. -/
theorem invalidSingle_fields32 :
    ∃ a b, Pair32 invalidSingle.signature.data.dropLast a b ∧
      a.head? ≠ some 0 ∧ b.head? ≠ some 0 ∧
      natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder := by
  let body := invalidSingle.signature.data.dropLast
  refine ⟨(body.drop 4).take 32, body.drop 38, ?_⟩
  unfold Pair32
  dsimp only [body]
  decide +kernel

/-- The parsable signature fails the independent ECDSA equation on
the 32 actual bytes of the missing-output digest. -/
theorem invalidSingle_verify :
    Ecdsa.verifyEncoded false invalidSingle.key.data invalidSingle.signature.data.dropLast
      Sighash.one.bytes = false := by
  decide +kernel

/-- The third input fails Script verification despite its matching
key commitment and two successful parser results. -/
theorem invalidSingle_rejects :
    scriptCheck .none invalidCoins 2 invalidSingle.tx = false := by
  have spent : invalidCoins[2]? = some invalidSingle.coin := rfl
  rw [scriptCheck_keyHash rfl invalidSingle.selected spent invalidSingle.seq invalidSingle.pk
    invalidSingle.size, decide_eq_true invalidSingle.same, Bool.true_and,
    keyHashSignature_code invalidSingle.size invalidSingle_fields.2.1,
    Sighash.legacy_single_bug _ _ (by decide) invalidSingle_fields.2.2.2.1]
  exact invalidSingle_verify

end BtcLean.Impl.ISA.Spend.LegacyHashExample
