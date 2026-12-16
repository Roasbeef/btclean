import BtcLean.Impl.ISA.Core.LegacyOutputModes
import BtcLean.Impl.ISA.Core.LegacyTrailer

/-!
  # Completing regular legacy signing messages

  The writer can stop before any output or after the entire effective
  vector. The final two writes then supply the lock time and method.

  Checked claims:
  * Every completed output prefix agrees with the independent preimage.
  * The two measured four-byte arguments complete that same preimage.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV BtcLean.Serialize BtcLean.Script.Sighash
open Spend

variable {body : TxBody} {i n : Nat} {method : UInt32} {hash sig : List UInt8}

/-- The original lock time and complete method follow the effective outputs. -/
theorem output_complete (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i)) (size : hash.length = 20) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) method
    SerializerOutputs.bytes b (outputCount body i method) ++ Codec.encode body.lockTime ++
      Codec.encode method = legacyPreimage (Spend.keyHashCode hash sig) body i method := by
  intro b
  have eq : Codec.encode b ++ Codec.encode method =
      legacyPreimage (Spend.keyHashCode hash sig) body i method :=
    LegacySigning.preimage valid regular (LegacyInputs.keyHash_encoded size)
  rw [← eq, ← SerializerOutputs.complete b,
    outputCount_eq regular (LegacyInputs.keyHashScript hash sig size)]
  rfl

private theorem grows {n k : Nat} (b : TxBody) (le : n ≤ k)
    (fit : k ≤ b.outputs.val.length) :
    SerializerOutputs.bytes b n <+: SerializerOutputs.bytes b k := by
  induction le with
  | refl => exact ⟨[], List.append_nil _⟩
  | step _ ih =>
    rw [SerializerOutputs.step fit]
    exact (ih (by omega)).trans (List.prefix_append _ _)

/-- Every prefix through a complete output position agrees byte for byte
with the same portion of the independent preimage. -/
theorem output_take (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i)) (size : hash.length = 20)
    (fit : n ≤ outputCount body i method) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) method
    (legacyPreimage (Spend.keyHashCode hash sig) body i method).take
      (SerializerOutputs.bytes b n).length = SerializerOutputs.bytes b n := by
  intro b
  obtain ⟨rest, covered⟩ :=
    grows b fit (outputCount_eq regular (LegacyInputs.keyHashScript hash sig size)).le
  rw [← output_complete (sig := sig) valid regular size, ← covered]
  simp only [List.append_assoc]
  exact List.take_left

/-- A measured lock-time copy and the four bytes of the supplied method
complete the regular preimage in wire order. -/
theorem HeaderAt.finish_method {m heap other : Memory} {src ptr : Word}
    (h : HeaderAt m body) (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i)) (size : hash.length = 20)
    (lock : readLE heap src 4 = readLE m (transaction + 52) 4)
    (tag : readLE other ptr 4 = method.toBitVec.zeroExtend 64) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) method
    SerializerOutputs.bytes b (outputCount body i method) ++ ShaReply.argument heap src 4 ++
      ShaReply.argument other ptr 4 =
        legacyPreimage (Spend.keyHashCode hash sig) body i method := by
  intro b
  rw [h.lockTime_copy lock, method_copy tag]
  exact output_complete valid regular size

end BtcLean.Impl.ISA.Core.Legacy
