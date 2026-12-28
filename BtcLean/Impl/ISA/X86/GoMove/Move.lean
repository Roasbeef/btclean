import BtcLean.Impl.ISA.BlockImages.GoMoveAMD64
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.WideCounts
import BtcLean.Impl.ISA.X86.Wide.Go

/-!
  # Short copies of Go's memmove on x86-64

  The hash functions copy at most 64 bytes with `runtime.memmove`. For such a
  size the function loads all bytes before it stores the first one. The
  pieces at both ends can overlap.

  Checked claims:
  * `leads_move`: the destination gets the bytes of the source. The function
    needs no stack, and it writes nothing else.
-/

namespace BtcLean.Impl.ISA.X86.GoMove

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen count_lower)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {fs d s : Word} {n w : Nat} {done : Nat → Prop}

/-- One piece less to copy. It was loaded before all stores. -/
theorem piece (e : Word) (small : w ≤ 8) (fit : e.toNat + w ≤ n) (short : n < 2 ^ 64)
    (h : PieceCopy m heap d s n fun j => done j ∧ ¬(e.toNat ≤ j ∧ j < e.toNat + w)) :
    PieceCopy m (storeLE w heap (d + e) (readLE m (s + e) w)) d s n done := by
  obtain ⟨o, rfl⟩ : ∃ o, e = word o := ⟨e.toNat, by simp [word]⟩
  have low : (word o).toNat = o % 2 ^ 64 := BitVec.toNat_ofNat ..
  have same : word o = BitVec.ofNat 64 (word o).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨h.changes.trans (.store (List.mem_singleton.mpr rfl) (off := (word o).toNat) fit
    (congrArg (d + ·) same) _ _), fun j lt some => ?_⟩
  have at_ : (d + word j - (d + word o)).toNat = (2 ^ 64 - o % 2 ^ 64 + j) % 2 ^ 64 := by
    rw [← BitVec.sub_sub, BitVec.add_comm d, BitVec.add_sub_cancel, word, word, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  simp only [storeLE, at_]
  by_cases inside : (word o).toNat ≤ j ∧ j < (word o).toNat + w
  · have : (2 ^ 64 - o % 2 ^ 64 + j) % 2 ^ 64 = j - o % 2 ^ 64 := by omega
    rw [this, ite_eq_left (by omega), readLE_byte _ _ small (by omega), word, word,
      BitVec.add_assoc]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right (by omega)]
    exact h.bytes j lt ⟨some, inside⟩

/-- The piece at the start. -/
theorem piece_first (small : w ≤ 8) (fit : w ≤ n) (short : n < 2 ^ 64)
    (h : PieceCopy m heap d s n fun j => done j ∧ ¬(0 ≤ j ∧ j < w)) :
    PieceCopy m (storeLE w heap d (readLE m s w)) d s n done := by
  simpa using piece 0#64 small (by simpa using fit) short (by simpa using h)

/-- A piece at a distance from the end. -/
theorem piece_last (x : Word) (small : w ≤ 8) (fit : w ≤ (-x).toNat) (le : (-x).toNat ≤ n)
    (short : n < 2 ^ 64) (h : PieceCopy m heap d s n fun j =>
      done j ∧ ¬(n ≤ j + (-x).toNat ∧ j + (-x).toNat < n + w)) :
    PieceCopy m (storeLE w heap (d + (BitVec.ofNat 64 n + x))
      (readLE m (s + (BitVec.ofNat 64 n + x)) w)) d s n done := by
  have at_ : BitVec.ofNat 64 n + x = BitVec.ofNat 64 (n - (-x).toNat) :=
    count_lower (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.neg_neg]) le
  have low : (BitVec.ofNat 64 (n - (-x).toNat)).toNat = n - (-x).toNat := toNat_small (by omega)
  rw [at_]
  refine piece _ small (by omega) short ⟨h.changes, fun j lt some => h.bytes j lt ⟨some.1, ?_⟩⟩
  have := some.2
  omega

/-- There is nothing left to copy. -/
theorem piece_none (h : ∀ j < n, ¬done j) : PieceCopy m m d s n done :=
  ⟨.refl, fun j lt no => absurd no (h j lt)⟩

/-- All pieces are in place. -/
theorem pieces (h : PieceCopy m heap d s n fun _ => True) : Copy m heap d s n :=
  fun i lt => h.bytes i lt trivial

/-- Run to the return and take the stores one by one. -/
local macro "move_done " code:ident : tactic => `(tactic|
  (x_run $code
   x_return
   refine pieces ?_
   repeat first
     | (with_reducible refine piece_first (by decide) ?_ ?_ ?_
        on_goal 1 => omega
        on_goal 1 => omega)
     | (with_reducible refine piece_last _ (by decide) ?_ ?_ ?_ ?_
        on_goal 1 => decide
        on_goal 1 => simp only [BitVec.reduceNeg, BitVec.reduceToNat]; omega
        on_goal 1 => omega)
     | (with_reducible refine piece _ (by decide) ?_ ?_ ?_
        on_goal 1 => simp only [BitVec.reduceToNat]; omega
        on_goal 1 => omega)
   refine piece_none fun j lt => ?_
   try simp only [BitVec.reduceNeg, BitVec.reduceToNat]
   omega))

set_option maxRecDepth 65536

/-- A copy of at most 64 bytes. -/
theorem leads_move (code : Loaded p (GoMoveAMD64.image .memmove) m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r) (top : Shown (reads p) 8 (r 4, 8))
    (count : r 1 = BitVec.ofNat 64 n) (few : n ≤ 64) (src : Shown (reads p) 1 (r 3, n))
    (dst : Owned (reads p) (writes p) 1 (r 0, n)) (gap : Apart (r 4, 8) (r 0, n)) :
    Leads p lib ⟨4787456#64, r, f, m, fs⟩ (Returned savedGo ⟨4787456#64, r, f, m, fs⟩ [(r 0, n)]
      fun _ heap => Copy m heap (r 0) (r 3) n) := by
  x_run code
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain rfl : n = 0 := by bv_omega
    x_run code
    x_return
    exact fun i lt => absurd lt (Nat.not_lt_zero i)
  have some : 0 < n := by bv_omega
  x_run code
  rw [toNat_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · move_done code
  x_run code
  rw [toNat_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain rfl : n = 3 := by omega
    move_done code
  x_run code
  rw [toNat_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain rfl : n = 4 := by omega
    move_done code
  x_run code
  rw [toNat_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · move_done code
  x_run code
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain rfl : n = 8 := by bv_omega
    move_done code
  x_run code
  rw [toNat_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · move_done code
  x_run code
  rw [toNat_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · move_done code
  x_run code
  rw [toNat_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · move_done code
  exact absurd few h

end BtcLean.Impl.ISA.X86.GoMove
