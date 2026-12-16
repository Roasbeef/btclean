import BtcLean.Impl.ISA.Spend.LegacyHashBadFields
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Independent rejections for zero and overflowing scalars

  Each third input reaches the signature check with the selected
  coin, matching generator key, strict DER framing and method one.
  The verification fails on the scalar values.

  Checked claims:
  * The two zero fields, the group order and both 33-byte cases
    fail Script on the same signing digest.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

set_option maxRecDepth 65536

/-- A zero or overflowing scalar forces the independent input
verdict to be false with the ordered coins and clear flags. -/
theorem BadScalarFields.reject {f : Fixture} (fields : BadScalarFields f) :
    scriptCheck .none allCoins 2 f.tx = false := by
  obtain ⟨_, ordered, spent, _, _, last, ⟨_, _, _, _, pair, bad⟩, digest⟩ := fields
  rw [scriptCheck_keyHash ordered f.selected spent f.seq f.pk f.size,
    decide_eq_true f.same, Bool.true_and, keyHashSignature_code f.size last]
  exact (congrArg (Ecdsa.verifyEncoded false f.key.data f.signature.data.dropLast) digest).trans
    (pair.reject bad _ _)

/-- The pair of zeros
fails Script at the selected input. -/
theorem zeroAll_rejects : scriptCheck .none allCoins 2 zeroAll.tx = false :=
  zeroAll_fields.reject

/-- The signature with the group order as its first scalar
fails Script at the selected input. -/
theorem orderAll_rejects : scriptCheck .none allCoins 2 orderAll.tx = false :=
  orderAll_fields.reject

/-- The signature with an oversized first field
fails Script at the selected input. -/
theorem wideFirstAll_rejects : scriptCheck .none allCoins 2 wideFirstAll.tx = false :=
  wideFirstAll_fields.reject

/-- The signature with an oversized second field
fails Script at the selected input. -/
theorem wideSecondAll_rejects : scriptCheck .none allCoins 2 wideSecondAll.tx = false :=
  wideSecondAll_fields.reject

end BtcLean.Impl.ISA.Spend.LegacyHashExample
