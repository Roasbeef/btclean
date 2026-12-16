import BtcLean.Impl.ISA.Spend.LegacyHashLaxSource
import BtcLean.Impl.ISA.Spend.KeyHashFlags
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # Two valid long signatures and two parser failures

  The signing digests do not change with the longer encoding.
  The order scalar and the malformed length instead cause two
  distinct reasons for rejecting a pushed signature.

  Checked claims:
  * Both signed spends pass with clear flags and fail under DERSIG.
  * Neither parser failure can pass under any flag record.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

private def laxSample (f : Fixture) : Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[f.tx], by change 1 < 2 ^ 64; decide⟩⟩

/-- The original script pushes a full-size element with the given
method. Each long body fails strict DER. The parser and independent
verdict coincide on these four examples. -/
def LaxExample (f : Fixture) (method : UInt8) (ok : Bool) : Prop :=
  (∃ b : Block, b.WeightWithinLimit ∧ f.tx ∈ b.txs.val) ∧
  allCoins.length = f.tx.body.inputs.val.length ∧ allCoins[2]? = some f.coin ∧
  keyParses f.key.data = true ∧ f.signature.data.length = 520 ∧
  f.signature.data.getLast? = some method ∧ Der.isStrict f.signature.data.dropLast = false ∧
  signatureParses f.signature.data.dropLast = ok ∧ scriptCheck .none allCoins 2 f.tx = ok

private theorem equalTest {x y : List UInt8} (eq : Der.parseLax x = Der.parseLax y)
    (key digest : List UInt8) :
    Ecdsa.verifyEncoded false key x digest = Ecdsa.verifyEncoded false key y digest := by
  simp only [Ecdsa.verifyEncoded, Bool.false_and, eq]

/-- The long ALL signature has the original signing digest and
satisfies the independent signature equation on input two. -/
theorem laxAll_accepts : scriptCheck .none allCoins 2 laxAll.tx = true := by
  have spent : allCoins[2]? = some laxAll.coin := rfl
  have last : laxAll.signature.data.getLast? = some 1 := by decide +kernel
  have diff : laxAll.signature.data ≠ laxAll.hash := by
    intro eq
    have len := (congrArg List.length eq).trans laxAll.size
    rw [show laxAll.signature.data.length = 520 by decide +kernel] at len
    contradiction
  have valid : 2 < laxAll.tx.body.inputs.val.length := by change 2 < 3; decide
  rw [scriptCheck_keyHash rfl laxAll.selected spent laxAll.seq laxAll.pk laxAll.size,
    decide_eq_true laxAll.same, Bool.true_and, keyHashSignature_code laxAll.size last,
    keyHashCode, ite_eq_right diff, Sighash.legacy_eq_digest _ _ valid (by decide),
    show (1 : UInt8).toUInt32 = 1 by rfl, laxAll_preimage, all_digest, equalTest lax_parses.1]
  exact signedAll_verify

/-- The long SINGLE signature verifies against the same digest one
as the original signed example on the missing-output path. -/
theorem laxSingle_accepts : scriptCheck .none allCoins 2 laxSingle.tx = true := by
  have spent : allCoins[2]? = some laxSingle.coin := rfl
  have old : signedCoins[2]? = some signedSingle.coin := rfl
  have last : laxSingle.signature.data.getLast? = some 0x83 := by decide +kernel
  have missing : laxSingle.tx.body.outputs.val.length ≤ 2 := by change 1 ≤ 2; decide
  have ok := signedSingle_accepts
  rw [scriptCheck_keyHash rfl signedSingle.selected old signedSingle.seq signedSingle.pk
    signedSingle.size, decide_eq_true signedSingle.same, Bool.true_and,
    keyHashSignature_code signedSingle.size signedSingle_fields.2.1,
    Sighash.legacy_single_bug _ _ (by decide) signedSingle_fields.2.2.2] at ok
  rw [scriptCheck_keyHash rfl laxSingle.selected spent laxSingle.seq laxSingle.pk laxSingle.size,
    decide_eq_true laxSingle.same, Bool.true_and, keyHashSignature_code laxSingle.size last,
    Sighash.legacy_single_bug _ _ (by decide) missing, equalTest lax_parses.2.1]
  exact ok

private theorem invalidBody {f : Fixture} (spent : allCoins[2]? = some f.coin)
    (ordered : allCoins.length = f.tx.body.inputs.val.length)
    (bad : signatureParses f.signature.data.dropLast = false) :
    scriptCheck .none allCoins 2 f.tx = false :=
  scriptCheck_failedParse ordered f.selected spent f.seq f.pk f.size (.inr bad)

/-- Both long signed payloads pass with clear flags. The order
scalar and malformed INTEGER length both fail. -/
theorem lax_examples :
    LaxExample laxAll 1 true ∧ LaxExample laxSingle 0x83 true ∧
    LaxExample laxOrder 1 false ∧ LaxExample laxMalformed 0x83 false := by
  have overflow : signatureParses laxOrder.signature.data.dropLast = false := by
    rw [signatureParses, lax_parses.2.2.1]
    rfl
  have malformed : signatureParses laxMalformed.signature.data.dropLast = false := by
    rw [signatureParses, lax_parses.2.2.2]
  refine ⟨⟨⟨laxSample laxAll, ?_, .head _⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_, laxAll_accepts⟩,
    ⟨⟨laxSample laxSingle, ?_, .head _⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_, laxSingle_accepts⟩,
    ⟨⟨laxSample laxOrder, ?_, .head _⟩, rfl, rfl, ?_, ?_, ?_, ?_, overflow,
      invalidBody rfl rfl overflow⟩,
    ⟨⟨laxSample laxMalformed, ?_, .head _⟩, rfl, rfl, ?_, ?_, ?_, ?_, malformed,
      invalidBody rfl rfl malformed⟩⟩ <;> decide +kernel

/-- With these four witness-free inputs, requiring strict DER
rejects both signatures that otherwise pass. The two parser
rejections are independent of all seven flags. -/
theorem LaxExample.flags {f : Fixture} {method : UInt8} {ok : Bool}
    (h : LaxExample f method ok) (flags : Flags) (empty : f.tx.inputWitness 2 = []) :
    scriptCheck flags allCoins 2 f.tx = (ok && !flags.derSig) := by
  obtain ⟨_, ordered, spent, _, _, _, strict, _, result⟩ := h
  rw [scriptCheck_keyHashFlags flags ordered f.selected spent f.seq f.pk f.size,
    result, strict, empty]
  simp

/-- The DERSIG flag alone distinguishes the two successful long
examples. The other two spends always reject. -/
theorem lax_flags (flags : Flags) :
    scriptCheck flags allCoins 2 laxAll.tx = (!flags.derSig) ∧
    scriptCheck flags allCoins 2 laxSingle.tx = (!flags.derSig) ∧
    scriptCheck flags allCoins 2 laxOrder.tx = false ∧
    scriptCheck flags allCoins 2 laxMalformed.tx = false := by
  obtain ⟨a, b, c, d⟩ := lax_examples
  rw [a.flags flags rfl, b.flags flags rfl, c.flags flags rfl, d.flags flags rfl]
  simp

end BtcLean.Impl.ISA.Spend.LegacyHashExample
