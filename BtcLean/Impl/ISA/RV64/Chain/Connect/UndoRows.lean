import BtcLean.Impl.ISA.RV64.Chain.Coins.UndoAt

/-!
# The undo data of a block

The undo data of a block is a vector with one entry for each transaction after the coinbase. Each
entry is a vector with the spent coins.

Checked claims:

* `UndoRows.through`: the entries survive a step that is apart from them.
* `UndoRows.push`: one more entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a : Word} {row : Word × List (Coin × Word)}
  {rows : List (Word × List (Coin × Word))} {F T : List (Word × Nat)} {R : Memory → Nat → Prop}
  {k : Nat} {m heap : Memory}

/-- The ranges of all entries outside of the vector itself. An entry has the address of its coins
and the coins. -/
def undoOwn (rows : List (Word × List (Coin × Word))) : List (Word × Nat) :=
  rows.flatMap fun row => undoRanges row.1 row.2.length row.2

/-- The entry at `a` has the coins `row`. -/
def UndoRow (p : Permissions) (H : Heap (Data p)) (a : Word) (row : Word × List (Coin × Word))
    (m : Memory) : Prop :=
  UndoHead a row.1 row.2.length row.2.length m ∧ UndoAt p H row.1 row.2.length row.2 m

/-- The vector at `a` starts with the entries `rows`. -/
def UndoRows (p : Permissions) (H : Heap (Data p)) (a : Word)
    (rows : List (Word × List (Coin × Word))) (m : Memory) : Prop :=
  ∀ j, ∀ lt : j < rows.length, UndoRow p H (a + BitVec.ofNat 64 (24 * j)) rows[j] m

/-- The entries survive a step that is apart from them. -/
theorem UndoRows.through (h : UndoRows p H a rows m) (step : Through H R F T k m heap)
    (used : H.Owned m a (24 * rows.length)) (one : ∀ q ∈ F ++ T, Apart q (a, 24 * rows.length))
    (two : ∀ g ∈ undoOwn rows, ∀ q ∈ F ++ T, Apart q g) : UndoRows p H a rows heap := by
  intro j lt
  obtain ⟨head, coins⟩ := h j lt
  have part : Part (a + BitVec.ofNat 64 (24 * j), 24) (a, 24 * rows.length) :=
    part_slice (by omega)
  have mine (g : Word × Nat) (mem : g ∈ undoRanges rows[j].1 rows[j].2.length rows[j].2) :
      g ∈ undoOwn rows := List.mem_flatMap.mpr ⟨_, List.getElem_mem lt, mem⟩
  exact ⟨head.copied (step.copy (taken_part used part) fun q mem => (one q mem).mono_right part),
    coins.through step (fun g mem f inside => two g (mine g mem) f (List.mem_append_left _ inside))
      (fun q inside => two _ (mine _ (.head _)) q (List.mem_append_right _ inside))
      fun g mem q inside => two g (mine g (.tail _ mem)) q (List.mem_append_right _ inside)⟩

/-- One more entry. -/
theorem UndoRows.push (h : UndoRows p H a rows m)
    (one : UndoRow p H (a + BitVec.ofNat 64 (24 * rows.length)) row m) :
    UndoRows p H a (rows ++ [row]) m := by
  intro j lt
  rcases Nat.lt_or_ge j rows.length with less | more
  · rw [List.getElem_append_left less]
    exact h j less
  · obtain rfl : j = rows.length := by
      rw [List.length_append, List.length_singleton] at lt
      omega
    rwa [List.getElem_concat_length rfl]

/-- The ranges with one more entry. -/
theorem undoOwn_push : undoOwn (rows ++ [row]) =
    undoOwn rows ++ undoRanges row.1 row.2.length row.2 := by
  simp [undoOwn]

end BtcLean.Impl.ISA.RV64.Chain
