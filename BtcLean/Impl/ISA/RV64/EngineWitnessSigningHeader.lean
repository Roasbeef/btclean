import BtcLean.Impl.ISA.RV64.EngineWitnessSigningMethod

/-!
  # The working transaction after output length selection

  Checked claims:
  * The selected output length is exactly the independent legacy count.
  * A nonempty output prefix still starts at the copied output array.
  * The length write preserves every saved argument and other header field.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script

variable {n : Nat} {dst : Word}

/-- The working header names all inputs and the correct output prefix.
Neither table allocation nor either original input bound has changed. -/
structure SigningHeader (body : TxBody) (i : Nat) (method : UInt8) (m : Memory) : Prop where
  /-- The original version is intact. -/
  version : (readLE m (signingSP + 72) 4).truncate 32 = body.version.toBitVec
  /-- Each input remains addressable by its original index. -/
  inputs : readLE m (signingSP + 80) 8 = TxCopy.inputTable
  /-- The input length is still the full count. -/
  count : readLE m (signingSP + 88) 8 = word body.inputs.val.length
  /-- The input capacity is still the full count. -/
  capacity : readLE m (signingSP + 96) 8 = word body.inputs.val.length
  /-- The output pointer and count identify precisely the chosen prefix. -/
  outputs : TxCopy.OutputSlice m (signingSP + 104) i body.outputs.val.length method.toUInt32
  /-- The output table has not been reallocated. -/
  room : readLE m (signingSP + 120) 8 = word body.outputs.val.length
  /-- The original lock time is intact. -/
  lock : (readLE m (signingSP + 128) 4).truncate 32 = body.lockTime.toBitVec

/-- The optional output-count write preserves the saved script pointer
and every other protected read. -/
theorem SigningFrame.length (change : Framed m heap (signingSP + 112) 8) :
    SigningFrame m heap :=
  ⟨fun _ _ _ gap => change _ _ (gap.storeField 40 8 (by decide)),
    change _ _ (separate (by decide) (by decide) (by decide))⟩

/-- A positive chosen length always names the real output table,
including the case where SINGLE keeps only the first output. -/
theorem SigningFields.choose (fields : SigningFields body m (signingSP + 72))
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (change : Framed m heap (signingSP + 112) 8)
    (length : readLE heap (signingSP + 112) 8 =
      word (TxCopy.outputCount i body.outputs.val.length method.toUInt32)) :
    SigningHeader body i method heap := by
  have same {x : Word} {k : Nat} (hi : x.toNat + k ≤ 2 ^ 64)
      (gap : (signingSP + 112).toNat + 8 ≤ x.toNat ∨ x.toNat + k ≤ (signingSP + 112).toNat) :
      readLE heap x k = readLE m x k := change _ _ (separate (by decide) hi gap)
  refine ⟨?_, ?_, ?_, ?_, ⟨length, ?_⟩, ?_, ?_⟩
  · rw [same (by decide) (by decide)]
    exact fields.version
  · rw [same (by decide) (by decide)]
    exact fields.inputs
  · rw [same (by decide) (by decide)]
    exact fields.count
  · rw [same (by decide) (by decide)]
    exact fields.capacity
  · intro pos
    have nonempty : body.outputs.val.length ≠ 0 := by
      unfold TxCopy.outputCount at pos
      split at pos
      · omega
      split at pos
      next single => exact fun h => regular ⟨single, h.symm ▸ Nat.zero_le i⟩
      omega
    rw [same (by decide) (by decide)]
    exact fields.outputs.trans (by rw [CloneArray.address, ite_eq_right nonempty]; rfl)
  · rw [same (by decide) (by decide)]
    exact fields.room
  rw [same (by decide) (by decide)]
  exact fields.lock

/-- Edits to fresh records leave all eight working words unchanged. -/
theorem SigningHeader.array (header : SigningHeader body i method m)
    (span : CloneSpan dst n) (change : Framed m heap dst n) :
    SigningHeader body i method heap := by
  have same {x : Word} {k : Nat} (hi : x.toNat + k ≤ 0x4070000) :
      readLE heap x k = readLE m x k := change x k (span.avoid (readable hi))
  obtain ⟨v, p, len, cap, ⟨size, ptr⟩, room, lock⟩ := header
  constructor <;> simp (disch := decide) only [TxCopy.OutputSlice, same] <;>
    first | assumption | exact ⟨size, ptr⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
