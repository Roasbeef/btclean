import BtcLean.Impl.ISA.Spend.LegacyHashParsedKey
import BtcLean.Impl.ISA.Spend.KeyHashLegacySingleFour

/-!
  # A signed P2PKH input at the four legacy hash returns

  The third input has no matching output. The legacy digest is
  the constant one regardless of the unlocking bytes. Use
  the public test scalar and nonce one so that both ECDSA values
  can be checked directly against the independent signing rule.

  Checked claims:
  * The two actual pushes parse and the selected Script check succeeds.
  * Both clients on both targets reach the specified digest.
  * This example stops before the linked signature checks return.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture
open private fixture from BtcLean.Impl.ISA.Spend.LegacyHashExample
open private generatorKey from BtcLean.Impl.ISA.Spend.LegacyHashParsedKey

set_option maxRecDepth 32768

-- The nonce point is the generator and the digest starts with byte 1.
private def r : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
private def s : Nat := r + 2 ^ 248
private def encoded : List UInt8 := Der.encode r s ++ [0x83]

/-- The third input pushes a strict DER signature followed by the
SINGLE and ANYONECANPAY byte and the uncompressed generator. -/
def signedSingle : Fixture :=
  fixture (71 :: (encoded ++ 65 :: generatorKey)) ⟨71, encoded⟩ ⟨65, generatorKey⟩
    (by decide +kernel)
    (.cons (rest := 65 :: generatorKey) (by decide +kernel) (by decide) (by decide +kernel)
      (.cons (rest := []) (by decide +kernel) (by decide +kernel) (by decide) .nil))
    (keyShape_of_parse (parseSec1_serializeUncompressed Point.generator_onCurve))

/-- The spent coins follow the same input order as the three-input transaction. -/
def signedCoins : List Coin := PositiveExample.coins.tail ++ [signedSingle.coin]

private def sampleBlock : Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[signedSingle.tx], by decide⟩⟩

/-- Both parsers succeed, the method byte selects SINGLE and the
third output is absent. -/
theorem signedSingle_fields :
    (keyParses signedSingle.key.data = true ∧
      signatureParses signedSingle.signature.data.dropLast = true) ∧
    signedSingle.signature.data.getLast? = some 0x83 ∧ Sighash.isSingle 0x83 ∧
    signedSingle.tx.body.outputs.val.length ≤ 2 := by
  decide +kernel

/-- The independently specified Script check accepts the signed input. -/
theorem signedSingle_accepts : scriptCheck .none signedCoins 2 signedSingle.tx = true := by
  have spent : signedCoins[2]? = some signedSingle.coin := rfl
  rw [scriptCheck_keyHash rfl signedSingle.selected spent signedSingle.seq signedSingle.pk
    signedSingle.size, decide_eq_true signedSingle.same, Bool.true_and]
  have key : parseSec1 signedSingle.key.data = some (Point.smul 1 Point.generator) := by
    rw [Point.smul_one Point.generator_onCurve]
    exact parseSec1_serializeUncompressed Point.generator_onCurve
  apply keyHashSignature_signed (r := r) (s := s) (hashType := 0x83)
    (k := 1) (by decide) (by decide) key
  rw [Sighash.legacy_single_bug _ _ (by decide) signedSingle_fields.2.2.2]
  decide +kernel

/-- All four checked paths reach their hash returns for the same
signed input with an expected signature result of true. -/
theorem signedSingle_digests :
    SingleDigests signedSingle.tx 2 signedSingle.input signedSingle.coin signedSingle.hash
      signedSingle.signature signedSingle.key 0x83 true := by
  obtain ⟨passed, last, single, missing⟩ := signedSingle_fields
  have weight : sampleBlock.WeightWithinLimit := by decide +kernel
  have member : signedSingle.tx ∈ sampleBlock.txs.val := .head _
  have spent : signedCoins[2]? = some signedSingle.coin := rfl
  have runs := single_digests_four_of_weight weight member rfl signedSingle.selected spent
    signedSingle.seq signedSingle.pk signedSingle.size signedSingle.same passed last single missing
  rw [signedSingle_accepts] at runs
  exact runs

/-- Reading the ABI slices and result pointers in those runs gives
the legacy digest one on all four binaries. -/
theorem signedSingle_readbacks :
    DigestReadbacks signedSingle.tx 2 signedSingle.input signedSingle.coin signedSingle.hash
      signedSingle.signature signedSingle.key 0x83 true Sighash.one :=
  signedSingle_digests.one signedSingle_fields.1.1 signedSingle_fields.2.2.1
    signedSingle_fields.2.2.2

end BtcLean.Impl.ISA.Spend.LegacyHashExample
