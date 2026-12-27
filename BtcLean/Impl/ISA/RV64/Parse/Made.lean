import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Parse.Tighter

/-!
  # Objects that a reader has built on RV64

  A record of an input, an output or a vector has a fixed size, and its long
  parts are in blocks of the allocator. Core moves records: a growing vector
  copies them to a larger block, and the constructor of a transaction takes
  over the vectors of its argument. `Made` says that a record can be moved. A
  copy of the first `k` bytes of the record represents the same value, as long
  as the blocks stay unchanged.

  Checked claims:
  * `Made.now`: the record represents the value where it is.
  * `Made.move`: so does a copy of the record.
  * `Made.since`: the record survives every step that leaves the bytes alone.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Chain Wide

/-- The record at `a` represents `x`. It has `step` bytes, of which the first
`k` matter, and its long parts are outside the set `away`. -/
def Made {p : Permissions} {α : Type} (H : Heap (Data p))
    (row : Permissions → Word → α → Memory → Prop) (k step : Nat) (away : Word → Prop) (a : Word)
    (x : α) (m : Memory) : Prop :=
  ∃ parts : Word → Prop, (∀ y, parts y → H.taken m y ∧ ¬away y) ∧
    ∀ b out, Shown p.readable 8 (b, step) → Copy m out b a k → (∀ y, parts y → out y = m y) →
      row (shut p fun y => parts y ∨ Hits (b, step) y) b x out

variable {p : Permissions} {α : Type} {H : Heap (Data p)}
  {row : Permissions → Word → α → Memory → Prop} {k step c : Nat} {away set : Word → Prop}
  {a b : Word} {x : α} {m heap out : Memory} {S gone : List (Word × Nat)}

/-- The record represents the value where it is. -/
theorem Made.now (h : Made H row k step away a x m) (shown : Shown p.readable 8 (a, step)) :
    ∃ parts : Word → Prop, (∀ y, parts y → H.taken m y ∧ ¬away y) ∧
      row (shut p fun y => parts y ∨ Hits (a, step) y) a x m := by
  obtain ⟨parts, fresh, all⟩ := h
  exact ⟨parts, fresh, all a m shown (fun _ _ => rfl) fun _ _ => rfl⟩

/-- A copy of the record represents the same value. The step in between may
have returned blocks, but not those of the record. -/
theorem Made.move (h : Made H row k step away a x m) (copy : Copy m heap b a k)
    (same : ∀ y, H.taken m y → ¬away y → heap y = m y ∧ H.taken heap y) :
    Made H row k step away b x heap := by
  obtain ⟨parts, fresh, all⟩ := h
  refine ⟨parts, fun y mem => ⟨(same y (fresh y mem).1 (fresh y mem).2).2, (fresh y mem).2⟩,
    fun b' out shown copy' keep => all b' out shown (copy_trans copy' copy) fun y mem => ?_⟩
  exact (keep y mem).trans (same y (fresh y mem).1 (fresh y mem).2).1

/-- A smaller set to avoid. -/
theorem Made.away (h : Made H row k step away a x m) (sub : ∀ y, set y → away y) :
    Made H row k step set a x m := by
  obtain ⟨parts, fresh, all⟩ := h
  exact ⟨parts, fun y mem => ⟨(fresh y mem).1, fun own => (fresh y mem).2 (sub y own)⟩, all⟩

/-- A larger set to avoid, if no byte of the difference is in use. -/
theorem Made.avoid (h : Made H row k step away a x m)
    (sub : ∀ y, set y → away y ∨ ¬H.taken m y) : Made H row k step set a x m := by
  obtain ⟨parts, fresh, all⟩ := h
  refine ⟨parts, fun y mem => ⟨(fresh y mem).1, fun own => ?_⟩, all⟩
  rcases sub y own with own | free
  · exact (fresh y mem).2 own
  · exact free (fresh y mem).1

/-- The record survives every step that leaves its bytes alone. -/
theorem Made.since (h : Made H row k step away a x m) (move : Since H gone S c m heap)
    (inside : ∀ q ∈ gone ++ S, ∀ y, Hits q y → away y) (copy : Copy m heap a a k) :
    Made H row k step away a x heap :=
  h.move copy fun y own free => move.keeps y own fun q mem => Nat.not_lt.mp fun hit =>
    free (inside q mem y hit)

end BtcLean.Impl.ISA.RV64.Parse
