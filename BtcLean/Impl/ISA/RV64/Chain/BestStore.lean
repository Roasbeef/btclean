import BtcLean.Impl.ISA.RV64.Chain.Go.Program
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Tauto

/-!
  # Where btcd keeps the best chain of full blocks

  The status of a block, the set of changed nodes, the view of the best chain and the
  coins change when the program connects a block. This module names their storage.

  Checked claims:
  * `BestStore.mem_renew`: the ranges with other ranges for the coins.
  * `BestStore.others_sub`, `BestStore.coins_sub`: the two parts of the ranges.
  * `BestStore.mem_remark`: the ranges with other ranges for the set.
  * `BestStore.rest_sub`, `BestStore.marks_sub`: the two parts of the ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The storage of the best chain. -/
structure BestStore where
  /-- The array of the view. -/
  array : Word
  /-- It has room for this number of nodes. -/
  room : Nat
  /-- The status bytes of the nodes. -/
  status : List (Word × Nat)
  /-- The nodes that the database does not have yet. -/
  dirty : Finset Word
  /-- The ranges of the set of these nodes. -/
  marks : List (Word × Nat)
  /-- The ranges of the coins. -/
  coins : List (Word × Nat)

/-- All these ranges. -/
def BestStore.ranges (s : BestStore) : List (Word × Nat) :=
  (s.array, 8 * s.room) :: (s.status ++ (s.marks ++ s.coins))

/-- All ranges except for those of the coins. -/
def BestStore.others (s : BestStore) : List (Word × Nat) :=
  (s.array, 8 * s.room) :: (s.status ++ s.marks)

variable {s : BestStore} {r : Word × Nat} {cs : List (Word × Nat)}

/-- The coins may move to other ranges. -/
theorem BestStore.mem_renew :
    r ∈ BestStore.ranges { s with coins := cs } ↔ r ∈ cs ∨ r ∈ s.others := by
  simp only [ranges, others, List.mem_cons, List.mem_append]
  tauto

/-- The other ranges belong to the storage. -/
theorem BestStore.others_sub (mem : r ∈ s.others) : r ∈ s.ranges :=
  mem_renew.mpr (.inr mem)

/-- The coins belong to the storage. -/
theorem BestStore.coins_sub (mem : r ∈ s.coins) : r ∈ s.ranges :=
  mem_renew.mpr (.inl mem)

/-- All ranges except for those of the set. -/
def BestStore.rest (s : BestStore) : List (Word × Nat) :=
  (s.array, 8 * s.room) :: (s.status ++ s.coins)

/-- The set may move to other ranges. -/
theorem BestStore.mem_remark {K : Finset Word} :
    r ∈ BestStore.ranges { s with marks := cs, dirty := K } ↔ r ∈ cs ∨ r ∈ s.rest := by
  simp only [ranges, rest, List.mem_cons, List.mem_append]
  tauto

/-- The other ranges belong to the storage. -/
theorem BestStore.rest_sub (mem : r ∈ s.rest) : r ∈ s.ranges :=
  mem_remark.mpr (.inr mem)

/-- The set belongs to the storage. -/
theorem BestStore.marks_sub (mem : r ∈ s.marks) : r ∈ s.ranges :=
  mem_remark.mpr (.inl mem)

/-- A status byte belongs to the ranges besides the set. -/
theorem BestStore.rest_status (mem : r ∈ s.status) : r ∈ s.rest :=
  .tail _ (List.mem_append_left _ mem)

/-- A range of the coins does too. -/
theorem BestStore.rest_coins (mem : r ∈ s.coins) : r ∈ s.rest :=
  .tail _ (List.mem_append_right _ mem)

end BtcLean.Impl.ISA.RV64.Chain
