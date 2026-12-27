import BtcLean.Impl.ISA.RV64.Chain.BtcdBuildAncestor

/-!
  # The fork of two block chains in the block index of btcd

  Two chains of nodes have a common part at the bottom. Its last block is the
  fork. A chain without a common block has the nil pointer as its fork.

  Checked claims:
  * `ForkAt.push`: a block that is not on the second chain does not change the
    fork.
  * `ForkAt.lift`: neither do blocks above the height of the second chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open Go

variable {S : Given}

/-- The node `back S t (lb.length - c)` is the last common block of two chains.
They have the same first `c` blocks. -/
structure ForkAt (S : Given) (a : Word) (l : List BlockHeader) (t : Word) (lb : List BlockHeader)
    (c : Nat) : Prop where
  /-- The first chain is long enough. -/
  le : c ≤ l.length
  /-- The second chain is long enough. -/
  le' : c ≤ lb.length
  /-- The two chains have the same node there. -/
  meet : back S a (l.length - c) = back S t (lb.length - c)
  /-- They have different nodes at each larger height. -/
  last : ∀ d, c < d → d ≤ l.length → d ≤ lb.length →
    back S a (l.length - d) ≠ back S t (lb.length - d)

/-- A block that is not on the second chain does not change the fork. -/
theorem ForkAt.push {a p t : Word} {h : BlockHeader} {rest lb : List BlockHeader} {c : Nat}
    (fork : ForkAt S p rest t lb c) (up : readLE S.start a 8 = p)
    (other : a ≠ back S t (lb.length - (rest.length + 1))) :
    ForkAt S a (h :: rest) t lb c := by
  subst up
  have le := fork.le
  refine ⟨by rw [List.length_cons]; omega, fork.le', ?_, fun d pos low low' => ?_⟩
  · rw [List.length_cons, Nat.succ_sub le, back]
    exact fork.meet
  · rw [List.length_cons] at low ⊢
    rcases Nat.lt_or_ge rest.length d with top | inside
    · obtain rfl : d = rest.length + 1 := by omega
      rw [Nat.sub_self, back]
      exact other
    · rw [Nat.succ_sub inside, back]
      exact fork.last d pos inside low'

/-- Blocks above the height of the second chain do not change the fork. -/
theorem ForkAt.lift {a t : Word} {l lb : List BlockHeader} {c k : Nat}
    (fork : ForkAt S (back S a k) (l.drop k) t lb c) (le : k + lb.length = l.length) :
    ForkAt S a l t lb c ∧
      back S (back S a k) ((l.drop k).length - c) = back S a (l.length - c) := by
  have walk (d : Nat) (low : d ≤ lb.length) :
      back S (back S a k) ((l.drop k).length - d) = back S a (l.length - d) := by
    rw [← back_add, List.length_drop]
    congr 1
    omega
  exact ⟨⟨by have := fork.le'; omega, fork.le', (walk c fork.le').symm.trans fork.meet,
    fun d pos _ low => (walk d low) ▸ fork.last d pos (by rw [List.length_drop]; omega) low⟩,
    walk c fork.le'⟩

end BtcLean.Impl.ISA.RV64.Chain
