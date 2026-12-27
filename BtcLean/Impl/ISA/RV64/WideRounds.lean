import BtcLean.Impl.ISA.Core.ShaDigest
import BtcLean.Impl.ISA.RV64.WideGo
import Mathlib.Tactic.IntervalCases

/-!
  # Rounds of loops over arrays in Go code on RV64

  The Go compiler clears and copies small arrays with loops of eight bytes a
  round.

  Checked claims:
  * The changes of consecutive rounds are the changes of one range.
  * `rv_round` closes one round of such a loop.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory State put readLE)
open BtcLean.Impl.ISA.Core.Sha (byte_read)
open BtcLean.Impl.ISA.Symbolic

variable {m : Memory}

/-- Offsets behind the first `k` rounds. -/
theorem next_offset (a : Word) (k j : Nat) :
    a + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (8 * k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- A change of the next eight bytes. -/
theorem next_changes {heap out : Memory} {a : Word} {k : Nat}
    (small : 8 * (k + 1) < 2 ^ 64) (one : Changes [(a, 8 * k)] m heap)
    (two : Changes [(a + BitVec.ofNat 64 (8 * k), 8)] heap out) :
    Changes [(a, 8 * (k + 1))] m out := by
  intro x gap
  have gap := gap _ (.head _)
  dsimp only at gap
  rw [two x, one x]
  all_goals
    refine List.forall_mem_singleton.mpr ?_
    dsimp only
    first | omega | bv_omega

/-- A byte in front of the next eight. -/
theorem next_old {heap out : Memory} {a : Word} {k j : Nat} (small : 8 * (k + 1) < 2 ^ 64)
    (two : Changes [(a + BitVec.ofNat 64 (8 * k), 8)] heap out) (lt : j < 8 * k) :
    out (a + BitVec.ofNat 64 j) = heap (a + BitVec.ofNat 64 j) := by
  refine two _ (List.forall_mem_singleton.mpr ?_)
  dsimp only
  bv_omega

/-- A pointer that reaches the start of the frame. -/
theorem own_add (a b : Word) : a = a + b ↔ 0#64 = b := by
  constructor <;> intro h
  · bv_omega
  · rw [← h, BitVec.add_zero]

/-- Two ways to say that the loop is over. -/
theorem over {α : Type} {c d : Prop} [Decidable c] [Decidable d] (h : c ↔ d) {x y : α} :
    (if c then x else y) = if d then x else y := by
  simp only [h]

/-- A loaded byte that is stored and loaded again. -/
theorem loaded_again (m : Memory) (a : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 8 ((BitVec.signExtend 64
      (BitVec.setWidth 8 (readLE m a 1))) >>> 0)) = readLE m a 1 := by
  rw [readLE, readLE, Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.add_zero]
  generalize m a = x
  bv_decide

/-- A loaded byte that is stored and loaded again. -/
theorem loaded_first (m : Memory) (a : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 8 ((BitVec.signExtend 64 (m a)) >>> 0)) =
      readLE m a 1 := by
  rw [readLE, readLE, Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.add_zero]
  generalize m a = x
  bv_decide

/-- Close one round of a loop over an array. The second name is the bound for
the number of the round. -/
macro "rv_round " code:ident lt:ident : tactic => `(tactic|
  (rv_run $code
   refine .done ⟨?_, ?_, ?_, ?_⟩
   · dsimp only
     refine over ?_
     first | rw [BitVec.add_right_inj] | rw [own_add]
     clear * - $lt
     bv_omega
   · first
       | (simp only [sortPut, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]; done)
       | exact ⟨_, by
           simp only [sortPut, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]; rfl⟩
   · dsimp only
     region
   · intro j lt
     dsimp only
     interval_cases j <;> simp only [readMemory, BitVec.add_zero] <;>
       first
       | (simp only [loaded_again, BitVec.add_assoc]; done)
       | (simp only [loaded_first, BitVec.add_assoc]; done)
       | rfl))

end BtcLean.Impl.ISA.RV64.Wide
