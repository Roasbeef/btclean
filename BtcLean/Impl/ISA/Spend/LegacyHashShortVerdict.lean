import BtcLean.Impl.ISA.Spend.LegacyHashShortFields
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Independent verdicts for sign padding and one-byte scalars

  The first signature differs from the signed fixture by replacing
  its second scalar with the other representative. The second uses
  two ones and fails the actual verification equation.

  Checked claims:
  * With clear flags the high-S partner also passes Script.
  * The two one-byte scalars parse but give a negative Script verdict.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

set_option maxRecDepth 65536

open private firstAll secondAll from BtcLean.Impl.ISA.Spend.LegacyHashAll

/-- Changing the second scalar to its high-S partner leaves the
verification equation true on the same key and signing digest. -/
theorem paddedAll_verify :
    Ecdsa.verifyEncoded false paddedAll.key.data paddedAll.signature.data.dropLast
      allDigest = true := by
  have paired := Ecdsa.verifyEncoded_eq_of_parseLax_sub false signedAll.key.data allDigest
    (sig := signedAll.signature.data.dropLast) (sig' := paddedAll.signature.data.dropLast)
    (r := firstAll) (s := secondAll) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact paired.trans signedAll_verify

/-- The pair of ones fails ECDSA on the original message and key. -/
theorem tinyAll_verify :
    Ecdsa.verifyEncoded false tinyAll.key.data tinyAll.signature.data.dropLast
      allDigest = false := by
  simp only [Ecdsa.verifyEncoded, Ecdsa.verifyLowS, Ecdsa.verify, Point.smul_eq_smulFast]
  decide +kernel

/-- The selected input reduces to ECDSA on the independently
calculated digest for either of these signatures. -/
theorem ShortAllFields.verdict {f : Fixture} (fields : ShortAllFields f) :
    scriptCheck .none allCoins 2 f.tx =
      Ecdsa.verifyEncoded false f.key.data f.signature.data.dropLast allDigest := by
  obtain ⟨_, ordered, spent, _, _, _, last, _, digest⟩ := fields
  rw [scriptCheck_keyHash ordered f.selected spent f.seq f.pk f.size,
    decide_eq_true f.same, Bool.true_and, keyHashSignature_code f.size last]
  exact congrArg (Ecdsa.verifyEncoded false f.key.data f.signature.data.dropLast) digest

/-- The padded signature passes Script at input two with clear flags. -/
theorem paddedAll_accepts : scriptCheck .none allCoins 2 paddedAll.tx = true :=
  paddedAll_fields.verdict.trans paddedAll_verify

/-- The two single-byte fields yield a parsed Script rejection at input two. -/
theorem tinyAll_rejects : scriptCheck .none allCoins 2 tinyAll.tx = false :=
  tinyAll_fields.verdict.trans tinyAll_verify

end BtcLean.Impl.ISA.Spend.LegacyHashExample
