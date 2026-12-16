import BtcLean.Impl.ISA.Core.LegacyCount
import BtcLean.Impl.ISA.Spend.SerializerOutputs

/-!
  # The output vector in a legacy SIGHASH_ALL message

  Method one rewrites the input scripts but leaves all outputs intact.
  Each output extends the previous stream with its amount, a CompactSize
  count, and the original script bytes.

  Checked claims:
  * The output count immediately follows the last modified input.
  * The next three fields encode the original output at the active position.
  * Every cursor gives a prefix of the independent signing preimage.
  * Lock time and the full method word complete that preimage.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Serialize BtcLean.Script.Sighash
open Spend

variable {body : TxBody} {i n : Nat} {hash sig : List UInt8}

/-- The original output count follows all signed inputs in method one. -/
theorem outputs_start (valid : i < body.inputs.val.length) (code : Script) :
    let b := LegacySigning.modified body i code 1
    SerializerOutputs.bytes b 0 = SerializerInputs.bytes b body.inputs.val.length ++
      CompactSize.encode (UInt64.ofNat body.outputs.val.length) := by
  intro b
  have count : body.inputs.val.length = b.inputs.val.length :=
    inputCount_eq (method := 1) valid code
  rw [SerializerOutputs.start, SerializerInputs.bytes, count, List.take_length,
    List.append_assoc (Codec.encode b.version) (CompactSize.encode _)]
  rfl

/-- Every active output contributes the original amount, script
length and raw script, in that order. -/
theorem outputs_step (code : Script) (active : n < body.outputs.val.length) :
    let b := LegacySigning.modified body i code 1
    let x := body.outputs.val[n]
    SerializerOutputs.bytes b (n + 1) = SerializerOutputs.bytes b n ++
      Codec.encode x.value ++ CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length) ++
      x.scriptPubKey.code.val := by
  intro b x
  have here : n < b.outputs.val.length := active
  rw [SerializerOutputs.step here, SerializerOutputs.fields]
  simp only [List.append_assoc]
  rfl

/-- The untouched lock time and full four-byte method complete
the independent preimage after the last output. -/
theorem outputs_complete (valid : i < body.inputs.val.length) (size : hash.length = 20) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) 1
    SerializerOutputs.bytes b body.outputs.val.length ++ Codec.encode body.lockTime ++
      Codec.encode (1 : UInt32) = legacyPreimage (Spend.keyHashCode hash sig) body i 1 := by
  intro b
  have eq : Codec.encode b ++ Codec.encode (1 : UInt32) =
      legacyPreimage (Spend.keyHashCode hash sig) body i 1 :=
    LegacySigning.preimage valid (fun h => Bool.noConfusion h.1) (LegacyInputs.keyHash_encoded size)
  rw [← eq, ← SerializerOutputs.complete b]
  rfl

private theorem grows {n k : Nat} (b : TxBody) (le : n ≤ k)
    (fit : k ≤ b.outputs.val.length) :
    SerializerOutputs.bytes b n <+: SerializerOutputs.bytes b k := by
  induction le with
  | refl => exact ⟨[], List.append_nil _⟩
  | step _ ih =>
    rw [SerializerOutputs.step fit]
    exact (ih (by omega)).trans (List.prefix_append _ _)

/-- Every completed output prefix agrees byte for byte with
the corresponding part of the independent method-one preimage. -/
theorem outputs_take (valid : i < body.inputs.val.length)
    (size : hash.length = 20) (fit : n ≤ body.outputs.val.length) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) 1
    (legacyPreimage (Spend.keyHashCode hash sig) body i 1).take
      (SerializerOutputs.bytes b n).length = SerializerOutputs.bytes b n := by
  intro b
  obtain ⟨rest, covered⟩ :=
    grows b fit (show body.outputs.val.length ≤ b.outputs.val.length from le_rfl)
  rw [← outputs_complete (sig := sig) valid size, ← covered]
  simp only [List.append_assoc]
  exact List.take_left

end BtcLean.Impl.ISA.Core.Legacy
