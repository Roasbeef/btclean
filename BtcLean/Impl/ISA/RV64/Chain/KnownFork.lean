import BtcLean.Impl.ISA.RV64.Chain.ForkAt
import BtcLean.Impl.ISA.RV64.Chain.KnownAt

/-!
  # The fork of two chains in btcd's block index

  Checked claims:
  * `KnownAt.fork`: two chains in the index have a fork, because they start with the same node.
  * `KnownAt.below`: both chains have the same blocks up to the fork.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {C : CoinView} {S : Given} {ks : List (Word × Nat)}
  {stored : Hash256 → Option BtcLean.Block} {g x t : Word} {bs cs : List BtcLean.Block} {c : Nat}

/-- Two chains in the index have a fork. -/
theorem KnownAt.fork (one : KnownAt G C S ks stored g x bs)
    (two : KnownAt G C S ks stored g t cs) :
    ∃ c, 0 < c ∧ ForkAt S x (C.after bs).headers t (C.after cs).headers c := by
  let meets (c : Nat) : Prop := c ≤ bs.length + 1 ∧ c ≤ cs.length + 1 ∧
    back S x (bs.length + 1 - c) = back S t (cs.length + 1 - c)
  have : DecidablePred meets := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  have first : meets 1 := ⟨by omega, by omega, by
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, one.base, two.base]⟩
  have found := Nat.findGreatest_spec (P := meets) (n := bs.length + 1) (by omega) first
  have pos := Nat.le_findGreatest (P := meets) (n := bs.length + 1) (by omega) first
  refine ⟨Nat.findGreatest meets (bs.length + 1), pos, ?_⟩
  have most {d : Nat} (lt : Nat.findGreatest meets (bs.length + 1) < d) (le : d ≤ bs.length + 1) :
      ¬meets d := Nat.findGreatest_is_greatest lt le
  generalize Nat.findGreatest meets (bs.length + 1) = c at found pos most
  constructor
  · rw [after_length]
    exact found.1
  · rw [after_length]
    exact found.2.1
  · rw [after_length, after_length]
    exact found.2.2
  · intro d lt le le' same
    rw [after_length] at le le' same
    rw [after_length] at same
    exact most lt le ⟨le, le', same⟩

/-- Both chains have the same blocks up to the fork. -/
theorem KnownAt.below (one : KnownAt G C S ks stored g x bs)
    (two : KnownAt G C S ks stored g t cs)
    (fork : ForkAt S x (C.after bs).headers t (C.after cs).headers c) (pos : 0 < c) :
    bs.drop (bs.length + 1 - c) = cs.drop (cs.length + 1 - c) := by
  have meet := fork.meet
  rw [after_length, after_length] at meet
  have first := one.drop (k := bs.length + 1 - c) (by omega)
  rw [meet] at first
  exact first.unique (two.drop (k := cs.length + 1 - c) (by omega))

end BtcLean.Impl.ISA.RV64.Chain
