import BtcLean.Impl.ISA.Core.LegacyLayout

/-!
  # Reading the transaction behind the Core checker

  The two vector capacities are exact. Their lengths follow from
  the two endpoints and the record strides. The last two header
  fields are adjacent four-byte values.

  Checked claims:
  * The recovered pointers and bounds match both transaction vectors.
  * Both scalar reads return all 32 bits of the original fields.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- The CTransaction header gives the exact input and output bounds,
version and lock time for the original transaction. -/
structure HeaderAt (m : Memory) (body : TxBody) : Prop where
  /-- The input vector starts with the first 104-byte record. -/
  inputStart : readLE m transaction 8 = 0x2500000
  /-- The input end follows the last record. -/
  inputEnd : readLE m (transaction + 8) 8 = entry 0x2500000 104 body.inputs.val.length
  /-- The input allocation ends at the same address. -/
  inputCap : readLE m (transaction + 16) 8 = entry 0x2500000 104 body.inputs.val.length
  /-- The output vector starts with the first 40-byte record. -/
  outputStart : readLE m (transaction + 24) 8 = 0x2900000
  /-- The output end follows the last record. -/
  outputEnd : readLE m (transaction + 32) 8 = entry 0x2900000 40 body.outputs.val.length
  /-- The output allocation ends at the same address. -/
  outputCap : readLE m (transaction + 40) 8 = entry 0x2900000 40 body.outputs.val.length
  /-- Version is the unmodified four-byte field. -/
  version : readLE m (transaction + 48) 4 = body.version.toBitVec.zeroExtend 64
  /-- Lock time follows the version. -/
  lockTime : readLE m (transaction + 52) 4 = body.lockTime.toBitVec.zeroExtend 64

variable {m : Memory} {body : TxBody} {i : Nat} {coin : Coin}

/-- The installed transaction exposes its original header and both
vector bounds at the address loaded from the checker. -/
theorem headerAt (h : Installed m (parts body i coin)) : HeaderAt m body := by
  have read : Installed m (header body) :=
    fun seg mem => h seg (List.mem_append_left _ (List.mem_append_right _ mem))
  refine ⟨read.wordAt (Segment.listed (i := 0) rfl),
    read.wordAt (Segment.listed (i := 1) rfl), read.wordAt (Segment.listed (i := 2) rfl),
    read.wordAt (Segment.listed (i := 3) rfl), read.wordAt (Segment.listed (i := 4) rfl),
    read.wordAt (Segment.listed (i := 5) rfl), ?_, ?_⟩
  · rw [read.fourAt (p := transaction + 48) (v := body.version.toBitVec.zeroExtend 64)
      (Segment.listed (i := 6) rfl)]
    simp
  · rw [read.fourAt (p := transaction + 52) (v := body.lockTime.toBitVec.zeroExtend 64)
      (Segment.listed (i := 7) rfl)]
    simp

/-- Both pointer differences are exact byte counts with no wrap. -/
theorem HeaderAt.sizes (h : HeaderAt m body) (limits : Spend.TxLimits body) :
    (readLE m (transaction + 8) 8).toNat =
      (readLE m transaction 8).toNat + 104 * body.inputs.val.length ∧
    (readLE m (transaction + 32) 8).toNat =
      (readLE m (transaction + 24) 8).toNat + 40 * body.outputs.val.length := by
  rw [h.inputStart, h.inputEnd, h.outputStart, h.outputEnd]
  have ni := limits.inputs
  have no := limits.outputs
  simp only [entry, word, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (0x2500000 : Word).toNat = 0x2500000 from rfl,
    show (0x2900000 : Word).toNat = 0x2900000 from rfl]
  constructor <;> omega

end BtcLean.Impl.ISA.Core.Legacy
