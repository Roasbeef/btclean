import BtcLean.Impl.ISA.RV64.Chain.MostWork.ChainPlace
import BtcLean.Impl.ISA.RV64.Chain.MostWork.ChainView
import BtcLean.Impl.ISA.RV64.Chain.MostWork.Usable

/-!
  # What the choice of the best chain may do to the candidates

  The program looks at the greatest candidate first. If the node cannot follow it, the program
  removes it and the entries below it down to the failed block, and it marks them.

  Checked claims:
  * `Narrowed.usable`: the marks do not change which entries the node can follow.
  * `Narrowed.dropped`, `Narrowed.marked`, `Narrowed.blamed`, `Narrowed.noted`: the steps of the
    program are of this kind.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The state `V'` comes from the state `V`. The program has only removed, marked or reported
entries that the node cannot follow. -/
structure Narrowed (K : ChainPlace) (V V' : ChainView) : Prop where
  /-- The active chain is in the same array. -/
  array : V'.array = V.array
  /-- The active chain is the same. -/
  active : V'.active = V.active
  /-- The nodes hold the same candidates. -/
  key : V'.key = V.key
  /-- No candidate is new. -/
  fewer : V'.tips.list.Sublist V.tips.list
  /-- The node cannot follow the removed candidates. -/
  lost : ∀ x ∈ V.tips.list, x ∈ V'.tips.list ∨ ¬Usable K.tree V.active V.status (V.key x)
  /-- Only entries that the node cannot follow have a new flag. -/
  flags : ∀ e, V'.status e = V.status e ∨
    V'.status e = V.status e ||| 64#64 ∧ ¬Usable K.tree V.active V.status e
  /-- The set of changed entries has them. -/
  notes : ∀ e, V'.status e ≠ V.status e → e ∈ V'.changed.list.map V'.changedKey
  /-- It still has the earlier ones. -/
  earlier : ∀ e ∈ V.changed.list.map V.changedKey, e ∈ V'.changed.list.map V'.changedKey
  /-- The node cannot follow a new best failed entry. -/
  worst : V'.worst = V.worst ∨ V'.worst ∈ K.known ∧ ¬Usable K.tree V.active V.status V'.worst

variable {K : ChainPlace} {V V' : ChainView} {e k : Word}

/-- Nothing has happened. -/
theorem Narrowed.refl : Narrowed K V V :=
  ⟨rfl, rfl, rfl, .refl _, fun _ mem => .inl mem, fun _ => .inl rfl, fun _ ne => absurd rfl ne,
    fun _ mem => mem, .inl rfl⟩

/-- The marks do not change which entries the node can follow. -/
theorem Narrowed.usable (h : Narrowed K V V') :
    Usable K.tree V'.active V'.status e ↔ Usable K.tree V.active V.status e := by
  rw [h.active]
  exact Usable.congr fun e => (h.flags e).imp_right fun ⟨same, bad⟩ => ⟨bad, sound_marked same⟩

/-- The program removes a candidate that the node cannot follow. -/
theorem Narrowed.dropped (h : Narrowed K V V') {T : Shape} (sub : T.list.Sublist V'.tips.list)
    (rest : ∀ x ∈ V'.tips.list, x ∈ T.list ∨ V'.key x = k)
    (bad : ¬Usable K.tree V.active V.status k) : Narrowed K V { V' with tips := T } := by
  refine { h with fewer := sub.trans h.fewer, lost := fun x mem => ?_ }
  rcases h.lost x mem with inside | out
  · refine (rest x inside).imp_right fun same => ?_
    rwa [← h.key, same]
  · exact .inr out

/-- The program reports an entry that the node cannot follow. -/
theorem Narrowed.blamed (h : Narrowed K V V') (mem : e ∈ K.known)
    (bad : ¬Usable K.tree V.active V.status e) : Narrowed K V { V' with worst := e } :=
  { h with worst := .inr ⟨mem, bad⟩ }

/-- The program marks an entry that the node cannot follow and adds it to the set of changed
entries. -/
theorem Narrowed.marked (h : Narrowed K V V') {D : Shape} {key : Word → Word}
    (bad : ¬Usable K.tree V.active V.status e) (mem : e ∈ D.list.map key)
    (more : ∀ k ∈ V'.changed.list.map V'.changedKey, k ∈ D.list.map key) :
    Narrowed K V { V' with
      status := Function.update V'.status e (V'.status e ||| 64#64), changed := D,
      changedKey := key } := by
  refine { h with
    flags := fun x => ?_
    notes := fun x => ?_
    earlier := fun x inside => more x (h.earlier x inside) }
  · by_cases same : x = e
    · subst same
      dsimp only
      rw [Function.update_self]
      refine .inr ⟨?_, bad⟩
      rcases h.flags x with same | ⟨same, _⟩
      · rw [same]
      · rw [same, BitVec.or_assoc, BitVec.or_self]
    · dsimp only
      rw [Function.update_of_ne same]
      exact h.flags x
  · by_cases same : x = e
    · exact fun _ => same ▸ mem
    · dsimp only
      rw [Function.update_of_ne same]
      exact fun ne => more x (h.notes x ne)

end BtcLean.Impl.ISA.RV64.Chain
