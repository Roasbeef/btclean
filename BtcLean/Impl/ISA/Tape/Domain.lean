import BtcLean.Impl.ISA.Tape.Atom
import BtcLean.Impl.ISA.Tape.Fact
import BtcLean.Impl.ISA.Tape.Knowledge
import BtcLean.Impl.ISA.Tape.Operand
import BtcLean.Impl.ISA.Tape.Sum
import BtcLean.Impl.ISA.Tape.Tree

/-!
  # What the analysis knows about a run

  Checked claims:
  * The first state of the analysis is correct for every run.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- One list of values continues another one. The last element of each list comes first. -/
def Extends (env env' : List Int) : Prop := ∀ i x, pick env i = some x → pick env' i = some x

/-- The description of a word fits its value. -/
def Sum.Describes (env : List Int) (words : List Word) (t : Sum) : Prop :=
  ∃ v, t.Is (pick env) v ∧ pick words t.index = some (BitVec.ofInt 64 v)

namespace Domain

/-- The state is correct for the values of the unknowns and the words. -/
structure Holds (s : Domain) (env : List Int) (words : List Word) : Prop where
  /-- The number of unknowns. -/
  count : env.length = s.count
  /-- The number of words. -/
  size : words.length = s.size
  /-- The unknowns have their bounds and definitions. -/
  atoms : s.atoms.Every fun a => ∃ x, a.Holds (pick env) x
  /-- The quotients are correct. -/
  facts : s.facts.Every (Fact.Holds (pick env))
  /-- The words fit their descriptions. -/
  nodes : s.nodes.Every (Sum.Describes env words)

end Domain

variable {env env' env'' : List Int} {words : List Word} {s : Domain} {t : Sum} {x : Int}

/-- A list continues itself. -/
theorem Extends.refl : Extends env env := fun _ _ => id

/-- Continuations compose. -/
theorem Extends.trans (one : Extends env env') (two : Extends env' env'') :
    Extends env env'' := fun i x h => two i x (one i x h)

/-- One more value. -/
theorem Extends.cons : Extends env (x :: env) := fun _ _ => pick_cons

/-- More unknowns do not matter for a word. -/
theorem Sum.Describes.mono (h : t.Describes env words) (more : Extends env env') :
    t.Describes env' words :=
  let ⟨v, fit, eq⟩ := h
  ⟨v, fit.mono more, eq⟩

namespace Domain

/-- The state before the first word. -/
def start : Domain := ⟨.nil, 0, .nil, .nil, 0⟩

/-- It is correct. -/
theorem start_holds : start.Holds [] [] := ⟨rfl, rfl, trivial, trivial, trivial⟩

end Domain

end BtcLean.Impl.ISA.Tape
