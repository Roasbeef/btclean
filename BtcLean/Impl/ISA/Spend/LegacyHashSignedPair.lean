import BtcLean.Impl.ISA.Core.SecpReadback
import BtcLean.Impl.ISA.Spend.LegacyHashParsedSignature

/-!
  # The two signature fields of the signed SINGLE example

  Read the signature back from the unlocking push. Its two fields
  fit the compact parser and neither has a leading zero. The
  script result determines the independent ECDSA result at the
  digest already obtained on all four paths.

  Checked claims:
  * Both 32-byte fields are in range and have a nonzero first byte.
  * Verification on the exact input and digest succeeds.
  * All four crypto calls admit consistent responses with verification code one.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

set_option maxRecDepth 32768

/-- The actual signature body supplies two 32-byte fields. Both start
with a nonzero byte and decode to integers below the group order. -/
theorem signedSingle_fields32 :
    ∃ a b, Pair32 signedSingle.signature.data.dropLast a b ∧
      a.head? ≠ some 0 ∧ b.head? ≠ some 0 ∧
      natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder := by
  let body := signedSingle.signature.data.dropLast
  refine ⟨(body.drop 4).take 32, body.drop 38, ?_⟩
  unfold Pair32
  dsimp only [body]
  decide +kernel

/-- The signed push has two unpadded 32-byte fields. -/
theorem signedSingle_paired :
    ∃ a b, Pair32 signedSingle.signature.data.dropLast a b ∧
      a.head? ≠ some 0 ∧ b.head? ≠ some 0 := by
  obtain ⟨a, b, pair, left, right, _⟩ := signedSingle_fields32
  exact ⟨a, b, pair, left, right⟩

/-- The independent ECDSA check succeeds for the exact key, signature
body and 32 digest bytes reached on all four paths. -/
theorem signedSingle_verified :
    Ecdsa.verifyEncoded false signedSingle.key.data signedSingle.signature.data.dropLast
      Sighash.one.bytes = true := by
  have check := signedSingle_accepts
  have spent : signedCoins[2]? = some signedSingle.coin := rfl
  rw [scriptCheck_keyHash rfl signedSingle.selected spent signedSingle.seq signedSingle.pk
    signedSingle.size, decide_eq_true signedSingle.same, Bool.true_and,
    keyHashSignature_code signedSingle.size signedSingle_fields.2.1,
    Sighash.legacy_single_bug _ _ (by decide) signedSingle_fields.2.2.2] at check
  exact check

/-- The key and signature in the signed example admit matching
parser, normalization and verification replies with return code one
for any faithful object representation. -/
theorem signedSingle_responses {encode : Point → Vector UInt8 64}
    {sig : Nat → Nat → Vector UInt8 64} (rep : Faithful encode sig) :
    ∃ a b p keyBytes compact normal status,
      Pair32 signedSingle.signature.data.dropLast a b ∧
      a.head? ≠ some 0 ∧ b.head? ≠ some 0 ∧
      parseSec1 signedSingle.key.data = some p ∧
      KeyResult encode signedSingle.key.data 1 keyBytes ∧
      CompactResult sig (a ++ b) 1 compact ∧
      NormalizeResult sig (natOfBytes a) (natOfBytes b) compact status normal ∧
      VerifyResult encode sig p (natOfBytes a) (Ecdsa.normalizeS (natOfBytes b))
        keyBytes normal Sighash.one.bytes 1 := by
  obtain ⟨a, b, pair, left, right, ha, hb⟩ := signedSingle_fields32
  obtain ⟨p, pk⟩ := Option.isSome_iff_exists.mp signedSingle_fields.1.1
  obtain ⟨keyBytes, compact, normal, status, code, publicKey, parsed, norm, checked, agrees⟩ :=
    rep.responses (digest := Sighash.one.bytes) pair pk ha hb (by decide)
  rw [signedSingle_verified, ite_eq_left rfl] at agrees
  subst code
  exact ⟨a, b, p, keyBytes, compact, normal, status, pair, left, right, pk, publicKey,
    parsed, norm, checked⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
