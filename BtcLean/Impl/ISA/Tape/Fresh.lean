import BtcLean.Impl.ISA.Tape.Residue

/-!
  # Words that become unknowns

  The inputs of a run are unknowns. If the polynomials cannot express the result of an operation,
  this result is a new unknown, too.

  Checked claims:
  * A new unknown describes the word.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect (forceNat forceNat_eq)

namespace Domain

/-- A new unknown for a word that is not greater than a number. -/
def fresh (s : Domain) (high : Int) : Option (Domain × Num) :=
  forceNat (s.count + 1) fun n => match Nat.blt n Terms.width with
  | true => some (⟨s.atoms.insert (scramble s.count) ⟨s.count, 0, high, 0, []⟩, n,
      s.facts, s.nodes, s.size⟩, ⟨[(n, 1)], 0, high⟩)
  | false => none

variable {s s' : Domain} {env : List Int} {words : List Word} {y : Num} {high : Int} {w : Word}

/-- A new unknown describes the word. -/
theorem fresh_exact (h : s.Holds env words) (eq : s.fresh high = some (s', y))
    (bound : (w.toNat : Int) ≤ high) : s'.Holds ((w.toNat : Int) :: env) words ∧
      y.Is (pick ((w.toNat : Int) :: env)) w.toNat := by
  unfold fresh at eq
  rw [forceNat_eq] at eq
  split at eq
  · rename_i small
    cases eq
    have last : pick ((w.toNat : Int) :: env) s.count = some (w.toNat : Int) :=
      h.count ▸ pick_last
    have more : Extends env ((w.toNat : Int) :: env) := .cons
    refine ⟨⟨congrArg (· + 1) h.count, h.size, ?_, ?_, ?_⟩, ?_, ?_, bound⟩
    · exact (h.atoms.mono fun a ⟨x, hx⟩ => ⟨x, hx.mono more⟩).insert
        ⟨_, last, Int.natCast_nonneg _, bound, fun ne => absurd rfl ne⟩
    · exact h.facts.mono fun f hf => hf.mono more
    · exact h.nodes.mono fun t ht => ht.mono more
    · exact unit_value (Nat.blt_eq.mp small) last
    · exact Int.natCast_nonneg _
  · contradiction

/-- A new unknown describes the word. -/
theorem fresh_holds (h : s.Holds env words) (eq : s.fresh high = some (s', y))
    (bound : (w.toNat : Int) ≤ high) : ∃ env', Extends env env' ∧ s'.Holds env' words ∧
      y.Is (pick env') w.toNat :=
  ⟨_, .cons, fresh_exact h eq bound⟩

end Domain

end BtcLean.Impl.ISA.Tape
