import BtcLean.Impl.ISA.RV64.Chain.MerkleRound

/-!
  # Core's `ComputeMerkleRoot` on RV64

  The function gets the hashes in a vector and overwrites them level by level.
  It stores the root at the place that the caller names, and the flag for
  equal neighbours if the caller asks for it.

  Checked claims:
  * `leads_levels`: the rounds end with one hash, the root.
  * `leads_merkleRoot`: the function stores the root and the flag of
    `computeMerkleRoot`. The vector then holds a live block or none, so that
    the caller can return it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell v b c : Word}
  {n cap size : Nat} {m heap : Memory} {r u : Nat → Word} {xs : List Hash256} {f : Bool}

/-- One round of the model. -/
theorem root_step (some : 1 < xs.length) : computeMerkleRoot xs =
    ((computeMerkleRoot (foldLevel xs)).1,
      levelMutation xs || (computeMerkleRoot (foldLevel xs)).2) := by
  match xs, some with
  | x :: y :: rest, _ => rw [computeMerkleRoot]

/-- A single hash has no equal neighbour. -/
theorem few_flag (few : ¬1 < xs.length) : (computeMerkleRoot xs).2 = false := by
  match xs, few with
  | [], _ => rw [computeMerkleRoot]
  | [_], _ => rw [computeMerkleRoot]
  | _ :: _ :: _, few => simp at few

/-- Room for more requests is room for fewer. -/
theorem room_part {j k : Nat} (h : H.room m (k + j)) : H.room m k := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih (H.room_less m _ h)

/-- The rounds are over. The vector holds at most one hash. -/
structure Bottom (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v b : Word)
    (n cap : Nat) (r : Nat → Word) (m : Memory) (xs : List Hash256) (f : Bool) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The frame. -/
  saved : RootSaved p lib cell r heap
  /-- The level. -/
  level : ∃ c size ys, Level p H v b n cap r m c size ys heap ∧ ys.length ≤ 1 ∧ u 18 = c ∧
    u 26 = c + BitVec.ofNat 64 (32 * ys.length) ∧
    (computeMerkleRoot ys).1 = (computeMerkleRoot xs).1
  /-- The flag. -/
  flag : r 12 ≠ 0#64 → u 20 = if f || (computeMerkleRoot xs).2 then 1#64 else 0#64
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 112#64
  /-- The place of the flag. -/
  u21 : u 21 = r 12
  /-- The place of the result. -/
  u22 : u 22 = r 10
  /-- The address of the guard. -/
  u24 : u 24 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 27] u r

/-- What the caller promises about the libraries. -/
structure RootCover (p : Permissions) (lib : Library) (H : Heap (Data p)) : Prop where
  /-- Memory comparison. -/
  compare : lib.Covers (compareLibrary p)
  /-- The double hash of pairs. -/
  pairs : lib.Covers (pairLibrary p)
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)

set_option maxRecDepth 65536 in
/-- An even level needs no more hashes. -/
theorem leads_even (site : RootSite p H v b n cap r m) (even : xs.length % 2 = 0)
    (saved : RootSaved p lib cell r heap)
    (level : Level p H v b n cap r m c size xs heap) (regs : RootRegs cell v c f r u) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase + 84#64, u, heap⟩
      (Reached (coreRV64ComputeMerkleRootBase + 88#64)
        (Padded p lib H cell v b n cap r m xs f)) := by
  have code' := saved.code .computeMerkleRoot
  have regs' := regs
  obtain ⟨u2, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs'
  have last := level.row.last
  have vector := site.vector
  rv_run code' 88
  refine .done ⟨rfl, saved, c, size, xs, level, ?_, ?_, even, Nat.le_refl _, by omega, rfl⟩
  · constructor <;> (try dsimp only) <;> rv_fact
  · rv_fact

/-- The flag after one more round. -/
theorem scanned_step (asked : r 12 ≠ 0#64) (some : 1 < xs.length) :
    (scanned (r 12) f xs || (computeMerkleRoot (foldLevel xs)).2) =
      (f || (computeMerkleRoot xs).2) := by
  rw [scanned, ite_eq_right asked, root_step some, Bool.or_assoc]

/-- All rounds. -/
theorem leads_levels (cover : RootCover p lib H) (site : RootSite p H v b n cap r m)
    (room : ∃ k, H.room m (k + units (64 * n))) (some : 1 < xs.length)
    (now : LevelRound p lib H cell v b n cap r m xs f u heap) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase + 76#64, u, heap⟩
      (Reached (coreRV64ComputeMerkleRootBase + 158#64)
        (Bottom p lib H cell v b n cap r m xs f)) := by
  induction size : xs.length using Nat.strong_induction_on generalizing xs f u heap with
  | _ size ih =>
  subst size
  obtain ⟨saved, c, size, level, regs, u9, u26⟩ := now
  have pad : Leads p lib ⟨coreRV64ComputeMerkleRootBase + 76#64, u, heap⟩
      (Reached (coreRV64ComputeMerkleRootBase + 88#64)
        (Padded p lib H cell v b n cap r m xs (scanned (r 12) f xs))) := by
    refine (leads_scan cover.compare site some saved level regs u9 u26).bind ?_
    rintro ⟨_, u, heap⟩ ⟨pc, saved, level, regs, u26⟩
    dsimp only at pc saved level regs u26
    subst pc
    rcases Nat.mod_two_eq_zero_or_one xs.length with even | odd
    · rw [parted, ite_eq_left even]
      exact leads_even site even saved level regs
    · rw [parted, ite_eq_right (by omega)]
      exact leads_pad cover.heaps site room some odd saved level regs u26
  refine pad.bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, now⟩
  dsimp only at pc now
  subst pc
  refine (leads_pairs cover.pairs site some now).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, now⟩
  dsimp only at pc now
  subst pc
  have first : (computeMerkleRoot (foldLevel xs)).1 = (computeMerkleRoot xs).1 := by
    rw [root_step some]
  by_cases more : 1 < (foldLevel xs).length
  · rw [ite_eq_left more]
    refine (ih _ (by rw [foldLevel_length]; omega) more now rfl).mono ?_
    rintro ⟨_, u, heap⟩ ⟨pc, saved, ⟨c, size, ys, level, few, u18, u26, root⟩, flag, u2, u21, u22,
      u24, kept⟩
    exact ⟨pc, saved, ⟨c, size, ys, level, few, u18, u26, root.trans first⟩,
      fun asked => scanned_step (f := f) asked some ▸ flag asked, u2, u21, u22, u24, kept⟩
  · rw [ite_eq_right more]
    obtain ⟨saved, c, size, level, regs, u9, u26⟩ := now
    obtain ⟨u2, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs
    refine .done ⟨rfl, saved, ⟨c, size, _, level, by omega, u18, u26, first⟩,
      fun asked => ?_, u2, u21, u22, u24, kept⟩
    rw [← scanned_step asked some, few_flag more, Bool.or_false]
    exact u20

/-- The vector at the start, after the function has stored its frame. -/
theorem Level.start (site : RootSite p H v b n cap r m) (row : Row p H v b cap xs m)
    (size : xs.length = n) (old : Changes [(r 2 - 4320#64, 4320)] m heap) :
    Level p H v b n cap r m b cap xs heap := by
  have now : Level p H v b n cap r m b cap xs m :=
    ⟨row, fun _ hit _ => hit, site.stackTaken, site.vectorTaken, .refl, fun _ _ live _ => live,
      fun k all => room_part all, fun _ => .inr ⟨size, rfl, fun _ => id⟩,
      by have := site.small; omega, fun none => ⟨rfl, none⟩⟩
  exact now.quiet site old .refl

/-- The start of the function. -/
theorem rootStart (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (site : RootSite p H v b n cap r m) (row : Row p H v b cap xs m) (size : xs.length = n) :
    Leads p lib ⟨coreRV64ComputeMerkleRootBase, r, m⟩ (fun t =>
      Reached (coreRV64ComputeMerkleRootBase + 76#64)
        (fun u heap => 1 < xs.length ∧ LevelRound p lib H cell v b n cap r m xs false u heap) t ∨
      Reached (coreRV64ComputeMerkleRootBase + 158#64)
        (Bottom p lib H cell v b n cap r m xs false) t) := by
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .computeMerkleRoot
  have site' := site
  obtain ⟨link, stack, vector, result, flag, stackTaken, vectorTaken, resultTaken, one, two, three,
    four, five, six, small, r11⟩ := site'
  have row' := row
  obtain ⟨first, last, full, own, wrap, live, fit, hashes⟩ := row'
  rv_run code' 76 158
  have limit : 32 * xs.length < 2 ^ 63 := by unfold largeLimit at small; omega
  rw [add_sub_cancel_word, toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun some => ?_
  · rv_run code' 158
    refine leads_pause (known := fun heap => RootSaved p lib cell r heap ∧
      Changes [(r 2 - 4320#64, 4320)] m heap) ⟨?_, by region⟩ ?_
    · constructor <;> rv_fact
    rintro heap ⟨saved, old⟩
    refine .done (.inr ⟨rfl, saved, ⟨b, cap, xs, .start site row size old, by omega, ?_, ?_, rfl⟩,
      fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩)
    all_goals try dsimp only
    all_goals first
      | (rw [few_flag (by omega)]; rv_fact; rfl)
      | rv_fact
  · rv_run code' 76
    rw [row_count limit]
    refine leads_pause (known := fun heap => RootSaved p lib cell r heap ∧
      Changes [(r 2 - 4320#64, 4320)] m heap) ⟨?_, by region⟩ ?_
    · constructor <;> rv_fact
    rintro heap ⟨saved, old⟩
    refine .done (.inl ⟨rfl, by omega, saved, b, cap, .start site row size old, ?_, ?_, ?_⟩)
    · constructor <;> (try dsimp only) <;> rv_fact
      rfl
    · rv_fact
    · rv_fact

end BtcLean.Impl.ISA.RV64.Chain
