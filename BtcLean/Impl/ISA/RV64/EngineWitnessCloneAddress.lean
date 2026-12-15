import BtcLean.Impl.ISA.RV64.EngineWitnessCloneSpan

/-!
  # Address arithmetic for the input and output tables

  Checked claims:
  * The cursor comparison is identical in the signed and unsigned ranges.
  * Advancing by a pointer and scaling the index yield the next slot.
  * The active input row and table slot are fresh and aligned.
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

variable {n count : Nat}

/-- A bounded list length and its active cursor have the same signed
and unsigned ordering as their natural indices. -/
theorem cloneBounds (limit : count ≤ 2 ^ 17) (lt : n < count) :
    (word n).toInt < (word count).toInt ∧ (word n).toNat < (word count).toNat := by
  simp only [word, BitVec.toInt, BitVec.toNat_ofNat]
  omega

/-- A machine shift by three indexes the pointer array in eight-byte steps. -/
theorem cloneAddress (base : Word) (n : Nat) :
    word n <<< 3 + base = base + word (8 * n) := by
  rw [BitVec.add_comm, word, word, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = a
  congr 1
  bv_decide

/-- Advancing the table pointer and incrementing the index select the same slot. -/
theorem cloneNext (base : Word) (n : Nat) :
    base + word (8 * n) + 8 = base + word (8 * (n + 1)) := by
  rw [Nat.mul_succ, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

/-- There is a fresh row and pointer slot at each input cursor. -/
theorem CloneInput.fresh (bound : n < 2 ^ 15) :
    CloneSpan (TxCopy.inputRows + word (96 * n)) 96 ∧
    CloneSpan (TxCopy.inputTable + word (8 * n)) 8 :=
  ⟨(show CloneSpan TxCopy.inputRows (96 * 2 ^ 15) by unfold CloneSpan; decide).field
      (by omega) (by decide) (by omega),
    (show CloneSpan TxCopy.inputTable (8 * 2 ^ 15) by unfold CloneSpan; decide).field
      (by omega) (by decide) (by omega)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
