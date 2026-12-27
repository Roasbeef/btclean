import BtcLean.Impl.ISA.RV64.Chain.MostWork.BlockTree
import Mathlib.Logic.Relation

/-!
  # Candidates that the node can follow

  Checked claims:
  * `Usable.congr`: the flags for a failed ancestor do not change which entries are usable, if
    only entries that are not usable get them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The node can move the active chain to the entry: a path of stored blocks that have not failed
goes down from the entry to the active chain, or below the first block. -/
def Usable (E : BlockTree) (active : List Word) (s : Word → Word) (e : Word) : Prop :=
  ∃ z, Relation.ReflTransGen (fun a b => Sound s a ∧ E.prev a = b) e z ∧
    (z = 0#64 ∨ E.Joined active z)

variable {E : BlockTree} {active : List Word} {s s' : Word → Word} {e : Word}

/-- The path has gone below the first block. -/
theorem Usable.root : Usable E active s 0#64 := ⟨_, .refl, .inl rfl⟩

/-- The path has met the active chain. -/
theorem Usable.joined (h : E.Joined active e) : Usable E active s e := ⟨_, .refl, .inr h⟩

/-- One more block. -/
theorem Usable.block (good : Sound s e) (rest : Usable E active s (E.prev e)) :
    Usable E active s e :=
  rest.imp fun _ => And.imp_left (.head ⟨good, rfl⟩)

/-- A usable entry is zero, or a part of the active chain, or a good block above a usable one. -/
theorem Usable.split (h : Usable E active s e) :
    e = 0#64 ∨ E.Joined active e ∨ Sound s e ∧ Usable E active s (E.prev e) := by
  obtain ⟨z, path, ends⟩ := h
  rcases path.cases_head with rfl | ⟨_, ⟨good, rfl⟩, rest⟩
  · exact ends.imp_right .inl
  · exact .inr (.inr ⟨good, z, rest, ends⟩)

/-- An entry that is not sound can only be usable as a part of the active chain. -/
theorem Usable.sound (h : Usable E active s e) (real : e ≠ 0#64) (off : ¬E.Joined active e) :
    Sound s e ∧ Usable E active s (E.prev e) := by
  exact (h.split.resolve_left real).resolve_left off

/-- Flags on entries that are not usable do not matter. -/
theorem Usable.congr (h : ∀ e, s' e = s e ∨ ¬Usable E active s e ∧ ¬Sound s' e) :
    Usable E active s' e ↔ Usable E active s e := by
  constructor
  · rintro ⟨z, path, ends⟩
    refine Relation.ReflTransGen.head_induction_on path (ends.elim (· ▸ .root) .joined) ?_
    rintro e _ ⟨good, rfl⟩ _ rest
    rcases h e with same | ⟨_, bad⟩
    · exact .block (by rwa [Sound, ← same]) rest
    · exact absurd good bad
  · rintro ⟨z, path, ends⟩
    refine (Relation.ReflTransGen.head_induction_on (motive := fun e _ =>
      Usable E active s e ∧ Usable E active s' e) path
        (ends.elim (· ▸ ⟨.root, .root⟩) fun on => ⟨.joined on, .joined on⟩) ?_).2
    rintro e _ ⟨good, rfl⟩ _ ⟨old, new⟩
    refine ⟨.block good old, ?_⟩
    rcases h e with same | ⟨bad, _⟩
    · exact .block (by rwa [Sound, same]) new
    · exact absurd (.block good old) bad

end BtcLean.Impl.ISA.RV64.Chain
