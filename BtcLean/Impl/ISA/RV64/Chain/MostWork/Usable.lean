import BtcLean.Impl.ISA.RV64.Chain.MostWork.BlockTree

/-!
  # Candidates that the node can follow

  Checked claims:
  * `Usable.congr`: the flags for a failed ancestor do not change which entries are usable, if
    only entries that are not usable get them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The node can move the active chain to the entry: all blocks from the active chain up to the
entry are stored, and none of them has failed. -/
inductive Usable (E : BlockTree) (active : List Word) (s : Word → Word) : Word → Prop
  /-- The path has gone below the first block. -/
  | root : Usable E active s 0#64
  /-- The path has met the active chain. -/
  | joined {e : Word} : E.Joined active e → Usable E active s e
  /-- One more block. -/
  | block {e : Word} : Sound s e → Usable E active s (E.prev e) → Usable E active s e

variable {E : BlockTree} {active : List Word} {s s' : Word → Word} {e : Word}

/-- An entry that is not sound can only be usable as a part of the active chain. -/
theorem Usable.sound (h : Usable E active s e) (real : e ≠ 0#64) (off : ¬E.Joined active e) :
    Sound s e ∧ Usable E active s (E.prev e) := by
  cases h with
  | root => exact absurd rfl real
  | joined on => exact absurd on off
  | block good rest => exact ⟨good, rest⟩

/-- Flags on entries that are not usable do not matter. -/
theorem Usable.congr (h : ∀ e, s' e = s e ∨ ¬Usable E active s e ∧ ¬Sound s' e) :
    Usable E active s' e ↔ Usable E active s e := by
  constructor
  · intro usable
    induction usable with
    | root => exact .root
    | joined on => exact .joined on
    | @block e good _ rest =>
      rcases h e with same | ⟨_, bad⟩
      · exact .block (by rwa [Sound, ← same]) rest
      · exact absurd good bad
  · intro usable
    induction usable with
    | root => exact .root
    | joined on => exact .joined on
    | @block e good rest ih =>
      rcases h e with same | ⟨bad, _⟩
      · exact .block (by rwa [Sound, same]) ih
      · exact absurd (.block good rest) bad

end BtcLean.Impl.ISA.RV64.Chain
