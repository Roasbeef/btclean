import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.Access

/-!
  # A pass over the rows of an array

  The legacy signature hash edits a private copy of the transaction, one
  fixed-size record at a time. Each step writes only its own record. The
  final contents of a record are therefore those of its own step applied to
  the initial memory.

  Checked claims:
  * Different rows do not overlap.
  * After a pass, each visited row holds the result of its own step, and the
    later rows and all bytes outside the array are unchanged.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The address of a row. -/
def rowAt (base : Word) (width j : Nat) : Word := base + word (width * j)

/-- A step writes only its own row. The value of a byte after the step depends
only on the value of that byte before it. -/
structure RowEdit (base : Word) (width : Nat) (edit : Nat → Memory → Memory) : Prop where
  /-- Bytes outside the row are unchanged. -/
  keep : ∀ j m, Changes [(rowAt base width j, width)] m (edit j m)
  /-- No other byte is read. -/
  point : ∀ j m heap x, heap x = m x → edit j heap x = edit j m x

/-- The memory after the first steps of a pass. -/
def pass (edit : Nat → Memory → Memory) (m : Memory) : Nat → Memory
  | 0 => m
  | i + 1 => edit i (pass edit m i)

variable {base : Word} {width n i q b : Nat} {edit : Nat → Memory → Memory} {m heap : Memory}

/-- A store changes a byte independently of all others. -/
theorem store_point (size : Nat) (a v x : Word) (same : heap x = m x) :
    storeLE size heap a v x = storeLE size m a v x := by
  unfold storeLE
  dsimp only
  split
  · rfl
  exact same

/-- Different rows of an array do not overlap. -/
theorem rows_apart (fits : width * n ≤ 2 ^ 64) (hi : i < n) (hq : q < n) (ne : q ≠ i) :
    DisjointRead (rowAt base width i) width (rowAt base width q) width := by
  intro b hb
  have low : width * i + width ≤ width * n := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  have high : width * q + width ≤ width * n := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hq
  have order : width * q + width ≤ width * i ∨ width * i + width ≤ width * q := by
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · left; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt
    right; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt
  have bound := base.isLt
  simp only [rowAt, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A row lies inside the array. -/
theorem row_inside (fits : width * n ≤ 2 ^ 64) (hq : q < n) {x : Word}
    (off : width * n ≤ (x - base).toNat) : width ≤ (x - rowAt base width q).toNat := by
  have high : width * q + width ≤ width * n := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hq
  have bound := base.isLt
  have place := x.isLt
  simp only [rowAt, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at off ⊢
  omega

/-- The pass writes only the array. -/
theorem RowEdit.array (h : RowEdit base width edit) (fits : width * n ≤ 2 ^ 64) (le : i ≤ n) :
    Changes [(base, width * n)] m (pass edit m i) := by
  induction i with
  | zero => exact .refl
  | succ i ih =>
    refine (ih (by omega)).trans fun x off => h.keep i _ x fun r mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    exact row_inside fits (by omega) (off _ (List.mem_singleton_self _))

/-- A later row is untouched. -/
theorem RowEdit.later (h : RowEdit base width edit) (fits : width * n ≤ 2 ^ 64) (hq : q < n)
    (le : i ≤ q) (hb : b < width) :
    pass edit m i (rowAt base width q + word b) = m (rowAt base width q + word b) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine (h.keep i _ _ fun r mem => ?_).trans (ih (by omega))
    obtain rfl := List.mem_singleton.mp mem
    exact rows_apart fits (by omega) hq (by omega) b hb

/-- A visited row holds the result of its own step. -/
theorem RowEdit.row (h : RowEdit base width edit) (fits : width * n ≤ 2 ^ 64) (le : i ≤ n)
    (hq : q < i) (hb : b < width) :
    pass edit m i (rowAt base width q + word b) = edit q m (rowAt base width q + word b) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with lt | rfl
    · refine (h.keep i _ _ fun r mem => ?_).trans (ih (by omega) lt)
      obtain rfl := List.mem_singleton.mp mem
      exact rows_apart fits (by omega) (by omega) (by omega) b hb
    exact h.point _ _ _ _ (h.later fits (by omega) le_rfl hb)

/-- Two memories that agree on a range give the same reads in it. -/
theorem read_same {a : Word} {size off count : Nat}
    (same : ∀ b < size, heap (a + word b) = m (a + word b)) (fits : off + count ≤ size) :
    readLE heap (a + word off) count = readLE m (a + word off) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [readLE, readLE, ih (by omega)]
    refine congrArg (fun b : BitVec 8 => _ ||| (b.zeroExtend 64 <<< (8 * count))) ?_
    have eq := same (off + count) (by omega)
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at eq

end BtcLean.Impl.ISA.Spend
