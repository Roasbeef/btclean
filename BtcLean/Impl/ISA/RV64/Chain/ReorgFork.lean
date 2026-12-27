import BtcLean.Impl.ISA.RV64.Chain.ForkAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainNodes
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.RV64.Chain.ReorgPath

/-!
  # The nodes above the fork of two chains

  Checked claims:
  * `ForkAt.unique`: two chains have one fork.
  * `chain_above` and `ForkAt.above_tip`: the nodes above the fork.
  * `climb_nodup`, `length_climb` and `mem_climb`: a list of nodes has each node once.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {S : Given} {a t : Word} {l lb : List BlockHeader} {c c' : Nat}

/-- Two chains have one fork. -/
theorem ForkAt.unique (one : ForkAt S a l t lb c) (two : ForkAt S a l t lb c') : c = c' := by
  rcases Nat.lt_trichotomy c c' with lt | eq | lt
  · exact absurd two.meet (one.last c' lt two.le two.le')
  · exact eq
  · exact absurd one.meet (two.last c lt one.le one.le')

/-- The nodes above a common block. -/
theorem chain_above (chain : ChainAt G S a l) (pos : 0 < c)
    (le : c ≤ l.length) : Above G S a (back S a (l.length - c)) (l.length - c) where
  last := rfl
  real := by
    obtain ⟨_, node⟩ := chain.node (k := l.length - c) (by omega)
    exact node.some
  few := by
    have := chain.short
    omega
  some j lt := by
    obtain ⟨_, node⟩ := chain.node (k := j) (by omega)
    exact node.some
  other j lt := chain.differ lt (by omega)
  own j lt := by
    obtain ⟨_, node⟩ := chain.node (k := j) (by omega)
    have part : Part (back S a j, 8) (back S a j, 112) := by region
    exact fun x hit => node.own x (part x hit)
  shown j lt := by
    obtain ⟨_, node⟩ := chain.node (k := j) (by omega)
    exact shown_prefix node.shown (by decide) (by decide)

/-- The nodes of the second chain above the fork. -/
theorem ForkAt.above_tip (fork : ForkAt S a l t lb c) (chain : ChainAt G S t lb) (pos : 0 < c) :
    Above G S t (back S a (l.length - c)) (lb.length - c) := by
  rw [fork.meet]
  exact chain_above chain pos fork.le'

/-- The list has each node once. -/
theorem climb_nodup (chain : ChainAt G S a l) {k : Nat} (le : k ≤ l.length) :
    (climb S a k).Nodup := by
  refine List.Nodup.map_on (fun i one j two same => ?_) (List.nodup_reverse.mpr List.nodup_range)
  rw [List.mem_reverse, List.mem_range] at one two
  rcases Nat.lt_trichotomy i j with lt | eq | lt
  · exact absurd same (chain.differ lt (by omega))
  · exact eq
  · exact absurd same.symm (chain.differ lt (by omega))

/-- The number of nodes in the list. -/
theorem length_climb (S : Given) (a : Word) (k : Nat) : (climb S a k).length = k := by
  simp [climb]

/-- A node of the list. -/
theorem mem_climb {k : Nat} {b : Word} : b ∈ climb S a k ↔ ∃ j < k, back S a j = b := by
  simp [climb]

end BtcLean.Impl.ISA.RV64.Chain
