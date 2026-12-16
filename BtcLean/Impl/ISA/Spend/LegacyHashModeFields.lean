import BtcLean.Impl.ISA.Spend.LegacyHashModeSource

/-!
  # The signing template and the spent transaction

  The independent Script check requests a digest using the actual
  last signature byte and the original spent output. Its committed
  message uses the same inputs and outputs as the signing template.

  Checked claims:
  * A signature produced on that message passes the selected Script check.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script

set_option maxRecDepth 65536


/-- The example's ordered spent coins, signing method and exact
digest come from the same selected input in a weight-bounded block. -/
def ModeFields (f : Fixture) (method : UInt8) (bytes : List UInt8) : Prop :=
  (∃ b : Block, b.WeightWithinLimit ∧ modeTx f ∈ b.txs.val) ∧
  allCoins.length = (modeTx f).body.inputs.val.length ∧ allCoins[2]? = some f.coin ∧
  keyParses f.key.data = true ∧ signatureParses f.signature.data.dropLast = true ∧
  Der.isStrict f.signature.data.dropLast = true ∧ f.signature.data.getLast? = some method ∧
  (modeTx f).body.outputs.val.length = 4 ∧
  (Sighash.legacy (keyHashCode f.hash f.signature.data) (modeTx f) 2 method.toUInt32).bytes =
    bytes

private def sampleMode (f : Fixture) : Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[modeTx f], by change 1 < 2 ^ 64; decide⟩⟩

variable {method : UInt8} {second : Nat} {bytes : List UInt8}

/-- A valid signature generated on the fixed four-output template
checks against the actual signed transaction. The derivation uses
the full method byte even when only its masked bits select records. -/
theorem modeSource_accepts (bound : second < groupOrder)
    (weight : (sampleMode (modeSource method second bound)).WeightWithinLimit)
    (long : 25 ≤ (modeSource method second bound).signature.data.length)
    (digest : (Sighash.digest (modeMessage method)).bytes = bytes)
    (signed : Ecdsa.sign 1 1 (natOfBytes bytes) = some (modeFirst, second)) :
    let f := modeSource method second bound
    ModeFields f method bytes ∧ scriptCheck .none allCoins 2 (modeTx f) = true := by
  let f := modeSource method second bound
  obtain ⟨r, rn, s, sn⟩ := Ecdsa.sign_lt signed
  have key : parseSec1 f.key.data = some (Point.smul 1 Point.generator) := by
    rw [Point.smul_one Point.generator_onCurve]
    exact parseSec1_serializeUncompressed Point.generator_onCurve
  have encoded : f.signature.data.dropLast = Der.encode modeFirst second := by
    change (Der.encode modeFirst second ++ [method]).dropLast = _
    rw [List.dropLast_concat]
  have last : f.signature.data.getLast? = some method := by
    change (Der.encode modeFirst second ++ [method]).getLast? = _
    exact List.getLast?_concat
  have different : f.signature.data ≠ f.hash := fun eq => by
    have len : f.signature.data.length = 20 := (congrArg List.length eq).trans f.size
    exact (by decide : ¬ 25 ≤ 20) (long.trans len.le)
  have hashed :
      (Sighash.legacy (keyHashCode f.hash f.signature.data) (modeTx f) 2 method.toUInt32).bytes =
        bytes := by
    have valid : 2 < (modeTx f).body.inputs.val.length := by change 2 < 3; decide
    have output : 2 < (modeTx f).body.outputs.val.length := by change 2 < 4; decide
    have message : Sighash.legacyPreimage (payToPubKeyHashScript f.hash)
        (modeTx f).body 2 method.toUInt32 = modeMessage method :=
      modeSource_preimage method second bound
    rw [keyHashCode, ite_eq_right different,
      Sighash.legacy_eq_digest _ _ valid (fun _ => output), message, digest]
  have passed : signatureParses f.signature.data.dropLast = true := by
    rw [encoded, signatureParses, Der.parseLax_encode rn sn]
    simpa only [decide_eq_true_eq] using And.intro r (And.intro rn (And.intro s sn))
  have ordered : allCoins.length = (modeTx f).body.inputs.val.length := rfl
  have spent : allCoins[2]? = some f.coin := rfl
  refine ⟨⟨⟨sampleMode f, weight, .head _⟩, ordered, spent, ?_, passed,
    by rw [encoded]; exact Der.isStrict_encode rn sn, last, rfl, hashed⟩, ?_⟩
  · change keyParses f.key.data = true
    rw [keyParses, key]
    rfl
  · change scriptCheck .none allCoins 2 (modeTx f) = true
    rw [scriptCheck_keyHash ordered (modeTx_selected f) spent f.seq f.pk f.size,
      decide_eq_true f.same, Bool.true_and, keyHashSignature_code f.size last, hashed, encoded]
    exact Ecdsa.verifyEncoded_encode_sign_of_parseSec1 (by decide) (by decide)
      (by rw [← digest]; exact Hash256.length_val _) signed key

end BtcLean.Impl.ISA.Spend.LegacyHashExample
