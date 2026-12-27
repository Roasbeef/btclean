import BtcLean.Impl.ISA.RV64.Chain.ChainChoice
import BtcLean.Impl.ISA.RV64.Chain.KnownFork
import BtcLean.Impl.ISA.RV64.Chain.KnownWork
import BtcLean.Impl.ISA.RV64.Chain.ReorgFork
import BtcLean.Impl.ISA.RV64.Chain.SwitchPlan

/-!
  # The plan of a reorganization

  Checked claims:
  * `KnownAt.switchBlock`: a node of a known chain belongs to a stored block.
  * `KnownAt.downward`, `KnownAt.upward`: the nodes above the fork belong to the blocks above it.
  * `ChainChoice.below`, `ChainChoice.above`: both chains have a block above the fork.
  * `ChainChoice.plan`: the blocks above the fork of the best chain and of a chain with more work
    are the plan of a reorganization, if no node above the fork has a failed check.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus.Pow
open Go

variable {G : Program} {C : CoinView} {S : Given} {ks : List (Word × Nat)}
  {stored : Hash256 → Option BtcLean.Block} {g y t x : Word} {W : Word → Word}
  {bs cs : List BtcLean.Block} {c : CoinState} {k j n : Nat}

/-- A node of a known chain belongs to a stored block. -/
theorem KnownAt.switchBlock (h : KnownAt G C S ks stored g x bs) {B : BtcLean.Block}
    (at_ : bs[k]? = some B) :
    SwitchBlock G C S stored (back S x k) B (bs.drop (k + 1)) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_
  have node := (h.drop lt.le).chain
  rw [List.drop_eq_getElem_cons lt, eq] at node
  exact ⟨node, (h.block k B at_).passes, (h.block k B at_).stored⟩

/-- The nodes above the fork, from the tip down. -/
theorem KnownAt.downward (h : KnownAt G C S ks stored g x bs) (le : k ≤ bs.length) :
    Downward G C S stored (descend S x k) (bs.take k) (bs.drop k) := by
  refine ⟨by simp [descend, le], fun i v B at_ here => ?_⟩
  have lt : i < k := by
    by_contra ge
    rw [List.getElem?_eq_none (by simp; omega)] at here
    cases here
  rw [List.getElem?_take_of_lt lt] at here
  obtain rfl : back S x i = v := by
    simpa [descend, lt] using at_
  have rest : (bs.take k).drop (i + 1) ++ bs.drop k = bs.drop (i + 1) := by
    conv_rhs => rw [← List.take_append_drop k bs]
    rw [List.drop_append_of_le_length (by simp; omega)]
  rw [rest]
  exact h.switchBlock here

/-- One entry of both lists for the branch. -/
theorem climb_get {i : Nat} {v : Word} {B : BtcLean.Block} (at_ : (climb S x k)[i]? = some v)
    (here : (bs.take k).reverse[i]? = some B) (le : k ≤ bs.length) :
    i < k ∧ back S x (k - 1 - i) = v ∧ bs[k - 1 - i]? = some B := by
  have size : (bs.take k).length = k := List.length_take_of_le le
  have lt : i < k := by
    by_contra ge
    rw [List.getElem?_eq_none (by rw [List.length_reverse, size]; omega)] at here
    cases here
  refine ⟨lt, ?_, ?_⟩
  · simpa [climb, lt] using at_
  · rwa [List.getElem?_reverse (by omega), size, List.getElem?_take_of_lt (by omega)] at here

/-- The blocks below an entry of the branch. -/
theorem branch_below {i : Nat} (le : k ≤ bs.length) (low : i ≤ k) :
    ((bs.take k).reverse.take i).reverse ++ bs.drop k = bs.drop (k - i) := by
  have size : (bs.take k).length = k := List.length_take_of_le le
  rw [List.take_reverse, List.reverse_reverse, size]
  conv_rhs => rw [← List.take_append_drop k bs]
  rw [List.drop_append_of_le_length (by omega)]

/-- The nodes above the fork, from the fork up. -/
theorem KnownAt.upward (h : KnownAt G C S ks stored g x bs) (le : k ≤ bs.length) :
    Upward G C S stored (climb S x k) (bs.take k).reverse (bs.drop k) := by
  have size : (bs.take k).length = k := List.length_take_of_le le
  refine ⟨by simp [climb, le], fun i v B at_ here => ?_⟩
  obtain ⟨lt, value, down⟩ := climb_get at_ here le
  subst value
  rw [branch_below le lt.le, show k - i = k - 1 - i + 1 by omega]
  exact h.switchBlock down

/-- A chain with more work is not a part of the best chain. -/
theorem ChainChoice.below (h : ChainChoice G C S ks stored g W y t cs)
    (known : KnownAt G C S ks stored g y bs)
    (fork : ForkAt S y (C.after bs).headers t (C.after cs).headers j) (pos : 0 < j)
    (more : chainWork (C.after cs).headers < chainWork (C.after bs).headers) : j ≤ bs.length := by
  have below := known.below h.tip fork pos
  by_contra! high
  rw [show bs.length + 1 - j = 0 by omega, List.drop_zero] at below
  rw [below] at more
  exact absurd (work_drop (by omega)) more.not_ge

/-- The best chain has another block above the fork if a chain with more work does not have a
failed check above the fork. -/
theorem ChainChoice.above (h : ChainChoice G C S ks stored g W y t cs)
    (known : KnownAt G C S ks stored g y bs) (limit : C.pow.powLimit < 2 ^ 256)
    (fork : ForkAt S y (C.after bs).headers t (C.after cs).headers j) (pos : 0 < j)
    (more : chainWork (C.after cs).headers < chainWork (C.after bs).headers)
    (other : ∀ B l, bs = B :: l →
      (C.after cs).headers.head?.map BlockHeader.hash ≠ some B.header.prevBlockHash)
    (clean : ∀ k, k = 1 ∨ k < bs.length + 1 - j → W (back S y k) &&& 12#64 = 0#64) :
    j ≤ cs.length := by
  have le := h.below known fork pos more
  have le' := fork.le'
  have meet := fork.meet
  have below := known.below h.tip fork pos
  rw [after_length] at le'
  rw [after_length, after_length] at meet
  by_contra! high
  rw [show cs.length + 1 - j = 0 by omega, List.drop_zero] at below
  rw [show cs.length + 1 - j = 0 by omega, back] at meet
  have size := congrArg List.length below
  rw [List.length_drop] at size
  have short : bs.length + 1 - j ≤ bs.length := by omega
  generalize bs.length + 1 - j = n at below meet clean size short
  have some : bs.length ≠ 0 := fun zero => by
    obtain rfl := List.length_eq_zero_iff.mp zero
    rw [List.drop_nil] at below
    rw [← below] at more
    exact more.false
  rcases Nat.lt_or_ge n 2 with low | two
  · obtain ⟨B, l, rfl⟩ := List.exists_cons_of_length_pos (Nat.pos_of_ne_zero some)
    have link := (known.block 0 B rfl).link
    interval_cases n
    · rw [List.drop_zero] at below
      rw [below] at more
      exact more.false
    · rw [show (B :: l).drop (0 + 1) = cs from below] at link
      exact other B l rfl link
  · have first := known.drop (k := 1) (by omega)
    have most := first.work_lt limit (k := n - 1) (by omega) (by rw [List.length_drop]; omega)
    rw [List.drop_drop, show 1 + (n - 1) = n by omega, below] at most
    have differ : back S y 1 ≠ y := (known.chain.differ (j := 0) (k := 1) (by omega) (by
      rw [after_length]
      omega)).symm
    obtain ⟨i, low, bad⟩ := h.most _ _ first differ most
    rw [← back_add] at bad
    rw [List.length_drop] at low
    rcases Nat.lt_or_ge (1 + i) n with lt | ge
    · exact bad (clean _ (.inr lt))
    · rw [show 1 + i = n + (1 + i - n) by omega, back_add, meet] at bad
      exact bad (h.clean (by omega))

/-- The blocks above the fork are the plan of a reorganization. -/
theorem ChainChoice.plan (h : ChainChoice G C S ks c.stored g W y t cs)
    (known : KnownAt G C S ks c.stored g y bs)
    (fork : ForkAt S y (C.after bs).headers t (C.after cs).headers j) (pos : 0 < j)
    (complete : ∀ l B, C.accepts (C.after l) B → C.exist (C.after l) B)
    (one : j ≤ bs.length) (two : j ≤ cs.length) (chain : c.chain = cs) (settled : c.ahead = none)
    (few : bs.length < 2 ^ 27) (few' : cs.length < 2 ^ 27) :
    SwitchPlan G C S W ks c t (C.after cs).headers (descend S t (cs.length + 1 - j))
      (climb S y (bs.length + 1 - j)) (cs.take (cs.length + 1 - j))
      (bs.take (bs.length + 1 - j)).reverse (cs.drop (cs.length + 1 - j))
      ((cs.drop (cs.length + 1 - j)).headD C.params.genesis) := by
  have below := known.below h.tip fork pos
  constructor
  · exact h.tip.downward (by omega)
  · rw [← below]
    exact known.upward (by omega)
  · rw [chain, List.take_append_drop]
  · rw [chain]
  · intro i v at_
    obtain ⟨-, eq⟩ : i < cs.length + 1 - j ∧ back S t i = v := by
      simpa [descend, List.getElem?_eq_some_iff] using at_
    exact eq.symm
  · obtain nil | ⟨B, l, eq⟩ : cs.drop (cs.length + 1 - j) = [] ∨
        ∃ B l, cs.drop (cs.length + 1 - j) = B :: l := by
      cases cs.drop (cs.length + 1 - j) <;> simp
    · rw [nil]
      exact ⟨[], rfl⟩
    · rw [eq]
      exact ⟨_, rfl⟩
  · obtain nil | ⟨B, l, eq⟩ : cs.drop (cs.length + 1 - j) = [] ∨
        ∃ B l, cs.drop (cs.length + 1 - j) = B :: l := by
      cases cs.drop (cs.length + 1 - j) <;> simp
    · rw [nil]
      exact h.root
    · rw [eq]
      exact ((h.tip.drop (k := cs.length + 1 - j) (by omega)).block 0 B (by rw [eq]; rfl)).stored
  · exact List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
  · exact List.ne_nil_of_length_pos (by rw [List.length_reverse, List.length_take]; omega)
  · intro B mem
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take (List.mem_reverse.mp mem))
    exact (known.block i B at_).start
  · exact settled
  · intro v mem
    obtain ⟨i, lt, rfl⟩ := mem_climb.mp mem
    exact known.status i (by omega)
  · intro i v B at_ here bit
    obtain ⟨lt, rfl, down⟩ := climb_get at_ here (by omega)
    rw [← below, branch_below (by omega) lt.le,
      show bs.length + 1 - j - i = bs.length + 1 - j - 1 - i + 1 by omega]
    have yes := h.checked _ B _ (by
      have := known.drop (k := bs.length + 1 - j - 1 - i) (by omega)
      obtain ⟨low, eq⟩ := List.getElem?_eq_some_iff.mp down
      rwa [List.drop_eq_getElem_cons low, eq] at this) bit
    exact ⟨yes, complete _ _ yes⟩
  · simp only [descend, List.length_map, List.length_range]
    omega
  · rw [length_climb]
    omega

end BtcLean.Impl.ISA.RV64.Chain
