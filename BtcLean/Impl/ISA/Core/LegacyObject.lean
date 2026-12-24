import BtcLean.Impl.ISA.Core.Bip143.OutputRow
import BtcLean.Impl.ISA.Core.LegacyInputRow

/-!
  # The caller's transaction in a legacy signature hash

  A transaction object has a header with the version, the lock time and
  two vectors. The legacy hash reads every record of both vectors.

  Checked claims:
  * The whole transaction survives every write in the stack block.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {z : Word × Nat} {sp tx : Word} {m heap : Memory} {body : TxBody}
  {os : List (Word × Nat)}

/-- A transaction object with all of its input and output records. -/
structure Object (ok : Word → Prop) (z : Word × Nat) (sp : Word) (m : Memory) (tx : Word)
    (body : TxBody) : Prop where
  /-- The header is a caller range. -/
  header : Foreign ok z sp tx 56
  /-- The version is at offset 48. -/
  version : (readLE m (tx + 48#64) 4).truncate 32 = body.version.toBitVec
  /-- The lock time is at offset 52. -/
  lockTime : (readLE m (tx + 52#64) 4).truncate 32 = body.lockTime.toBitVec
  /-- The input vector has one 104-byte record for each input. -/
  inputGap : (readLE m (tx + 8#64) 8).toNat =
    (readLE m tx 8).toNat + 104 * body.inputs.val.length
  /-- The input count is in the supported range. -/
  inputCount : body.inputs.val.length ≤ 2 ^ 15
  /-- The output vector has one 40-byte record for each output. -/
  outputGap : (readLE m (tx + 32#64) 8).toNat =
    (readLE m (tx + 24#64) 8).toNat + 40 * body.outputs.val.length
  /-- The output count is in the supported range. -/
  outputCount : body.outputs.val.length ≤ 2 ^ 17
  /-- Every input has its record. -/
  input : ∀ j x, body.inputs.val[j]? = some x →
    InputRow ok z sp m (readLE m tx 8 + word (104 * j)) x
  /-- Every output has its record. -/
  output : ∀ n x, body.outputs.val[n]? = some x →
    ∃ data, Bip143.OutputRow ok z sp m (readLE m (tx + 24#64) 8 + word (40 * n)) data x

/-- The transaction survives every write in the block. -/
theorem Object.after (h : Object ok z sp m tx body) (keep : Changes (spots sp os) m heap)
    (fit : Within z os) : Object ok z sp heap tx body := by
  have at0 : readLE heap tx 8 = readLE m tx 8 := (h.header.head 8 (by decide)).keep keep fit
  have at8 : readLE heap (tx + 8#64) 8 = readLE m (tx + 8#64) 8 :=
    (h.header.field 8 8 (by decide)).keep keep fit
  have at24 : readLE heap (tx + 24#64) 8 = readLE m (tx + 24#64) 8 :=
    (h.header.field 24 8 (by decide)).keep keep fit
  have at32 : readLE heap (tx + 32#64) 8 = readLE m (tx + 32#64) 8 :=
    (h.header.field 32 8 (by decide)).keep keep fit
  refine ⟨h.header, ?_, ?_, ?_, h.inputCount, ?_, h.outputCount, fun j x found => ?_,
    fun n x found => ?_⟩
  · exact (h.header.field 48 4 (by decide)).keep keep fit ▸ h.version
  · exact (h.header.field 52 4 (by decide)).keep keep fit ▸ h.lockTime
  · rw [at8, at0]
    exact h.inputGap
  · rw [at32, at24]
    exact h.outputGap
  · rw [at0]
    exact (h.input j x found).after keep fit
  · rw [at24]
    obtain ⟨data, row⟩ := h.output n x found
    exact ⟨data, row.after keep fit⟩

end BtcLean.Impl.ISA.Core.Legacy
