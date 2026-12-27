import BtcLean.Impl.ISA.RV64.Chain.Connect.OutputsAt

/-!
# The data for the script checks of a block

The function has an object of 296 bytes for the script checks of each transaction.
`CheckInputScripts` stores the hashes that all inputs share, and moves a vector with the spent
outputs into the object. The proof keeps the vector only, because the function returns its blocks at
the end.

Checked claims:

* `SpentRows.through`: the vectors survive a step that is apart from them.
* `SpentRows.push`: one more object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a b : Word} {own : List (Word × Nat)}
  {rows : List (List (Word × Nat))} {F T : List (Word × Nat)} {R : Memory → Nat → Prop}
  {k n : Nat} {m heap : Memory}

/-- The vector at `a` holds outputs in the ranges `own`, or it is empty and has no block. -/
def SpentOutputs (p : Permissions) (H : Heap (Data p)) (a : Word) (own : List (Word × Nat))
    (m : Memory) : Prop :=
  own = [] ∧ readLE m a 8 = 0#64 ∧ readLE m (a + 8#64) 8 = 0#64 ∧
    readLE m (a + 16#64) 8 = 0#64 ∨
  ∃ b outs, own = outputRanges b outs ∧ readLE m a 8 = b ∧
    readLE m (a + 8#64) 8 = b + BitVec.ofNat 64 (40 * outs.length) ∧
    readLE m (a + 16#64) 8 = b + BitVec.ofNat 64 (40 * outs.length) ∧ OutputsAt p H b outs m

/-- The objects at `a` have the vectors `rows`. The vector of an object is behind its first 264
bytes. -/
def SpentRows (p : Permissions) (H : Heap (Data p)) (a : Word) (rows : List (List (Word × Nat)))
    (m : Memory) : Prop :=
  ∀ j, ∀ lt : j < rows.length, SpentOutputs p H (a + BitVec.ofNat 64 (296 * j + 264)) rows[j] m

/-- The vector survives a step that is apart from it. -/
theorem SpentOutputs.through (h : SpentOutputs p H a own m) (step : Through H R F T k m heap)
    (used : H.Owned m a 24) (one : ∀ q ∈ F ++ T, Apart q (a, 24))
    (two : ∀ g ∈ own, ∀ q ∈ F ++ T, Apart q g) : SpentOutputs p H a own heap := by
  have copy := step.copy used one
  rcases h with ⟨none, first, last, edge⟩ | ⟨b, outs, eq, first, last, edge, outputs⟩
  · exact .inl ⟨none, by rv_fact, by rv_fact, by rv_fact⟩
  · subst eq
    exact .inr ⟨b, outs, rfl, by rv_fact, by rv_fact, by rv_fact, outputs.through step two⟩

/-- The vectors survive a step that is apart from them. -/
theorem SpentRows.through (h : SpentRows p H a rows m) (step : Through H R F T k m heap)
    (used : H.Owned m a (296 * rows.length)) (one : ∀ q ∈ F ++ T, Apart q (a, 296 * rows.length))
    (two : ∀ g ∈ rows.flatten, ∀ q ∈ F ++ T, Apart q g) : SpentRows p H a rows heap := by
  intro j lt
  have part : Part (a + BitVec.ofNat 64 (296 * j + 264), 24) (a, 296 * rows.length) :=
    part_slice (by omega)
  exact (h j lt).through step (taken_part used part) (fun q mem => (one q mem).mono_right part)
    fun g mem => two g (List.mem_flatten.mpr ⟨_, List.getElem_mem lt, mem⟩)

/-- One more object. -/
theorem SpentRows.push (h : SpentRows p H a rows m)
    (one : SpentOutputs p H (a + BitVec.ofNat 64 (296 * rows.length + 264)) own m) :
    SpentRows p H a (rows ++ [own]) m := by
  intro j lt
  rcases Nat.lt_or_ge j rows.length with less | more
  · rw [List.getElem_append_left less]
    exact h j less
  · obtain rfl : j = rows.length := by
      rw [List.length_append, List.length_singleton] at lt
      omega
    rwa [List.getElem_concat_length rfl]

end BtcLean.Impl.ISA.RV64.Chain
