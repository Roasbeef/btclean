import BtcLean.Impl.ISA.Spend.LegacyHashAllFields
import BtcLean.Crypto.Secp256k1.Jacobian

/-!
  # Independent P2PKH verdicts on the ordinary signing path

  These two calls use the same coins and digest. The first signature
  satisfies the signing equation. The second differs in one byte.
  The verified Jacobian implementation keeps the concrete negative
  calculation small enough for the kernel.

  Checked claims:
  * The valid signature passes ECDSA and the full Script check.
  * The altered signature fails ECDSA and the full Script check.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

set_option maxRecDepth 65536

open private firstAll secondAll from BtcLean.Impl.ISA.Spend.LegacyHashAll

/-- The public test scalar and nonce produce the first pair of scalars
when signing the digest of the full transaction. -/
theorem signedAll_signed :
    Ecdsa.sign 1 1 (natOfBytes allDigest) = some (firstAll, secondAll) := by
  decide +kernel

/-- The valid signature passes the independent verification equation. -/
theorem signedAll_verify :
    Ecdsa.verifyEncoded false signedAll.key.data signedAll.signature.data.dropLast
      allDigest = true := by
  have key : parseSec1 signedAll.key.data = some (Point.smul 1 Point.generator) := by
    rw [Point.smul_one Point.generator_onCurve]
    exact parseSec1_serializeUncompressed Point.generator_onCurve
  change Ecdsa.verifyEncoded false _ (Der.encode firstAll secondAll ++ [1]).dropLast _ = true
  rw [List.dropLast_concat]
  exact Ecdsa.verifyEncoded_encode_sign_of_parseSec1 (by decide) (by decide)
    (by decide) signedAll_signed key

/-- Changing the second scalar by one makes the verification
equation fail on these same digest bytes and generator key. -/
theorem invalidAll_verify :
    Ecdsa.verifyEncoded false invalidAll.key.data invalidAll.signature.data.dropLast
      allDigest = false := by
  simp only [Ecdsa.verifyEncoded, Ecdsa.verifyLowS, Ecdsa.verify, Point.smul_eq_smulFast]
  decide +kernel

/-- For either example the selected Script verdict reduces to
signature verification on the computed transaction digest. -/
theorem AllFields.verdict {f : Fixture} (fields : AllFields f) :
    scriptCheck .none allCoins 2 f.tx =
      Ecdsa.verifyEncoded false f.key.data f.signature.data.dropLast allDigest := by
  obtain ⟨_, ordered, spent, _, _, _, last, _, digest⟩ := fields
  rw [scriptCheck_keyHash ordered f.selected spent f.seq f.pk f.size,
    decide_eq_true f.same, Bool.true_and, keyHashSignature_code f.size last]
  exact congrArg (Ecdsa.verifyEncoded false f.key.data f.signature.data.dropLast) digest

/-- Script accepts the selected input of the signed transaction. -/
theorem signedAll_accepts : scriptCheck .none allCoins 2 signedAll.tx = true :=
  signedAll_fields.verdict.trans signedAll_verify

/-- Script rejects the selected input of the transaction with the altered signature. -/
theorem invalidAll_rejects : scriptCheck .none allCoins 2 invalidAll.tx = false :=
  invalidAll_fields.verdict.trans invalidAll_verify

end BtcLean.Impl.ISA.Spend.LegacyHashExample
