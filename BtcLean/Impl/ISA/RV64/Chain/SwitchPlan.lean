import BtcLean.Impl.ISA.RV64.Chain.Go.CoinState
import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock

/-!
  # What a reorganization starts from

  Checked claims:
  * `SwitchPlan.one`, `SwitchPlan.two`: the numbers of nodes and of blocks agree.
  * `SwitchPlan.first`: the first node to detach is the tip.
  * `SwitchPlan.last`: the last node to detach comes behind the fork.
  * `SwitchPlan.next`: the first node to attach comes behind the fork as well.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Consensus
open Go

/-- The best chain has the blocks `xs` on top of the blocks `F`, and their nodes are `vs`. The
other branch has the blocks `ys`, and their nodes are `ws`. The status bytes are at `status`,
and `W` has their values. The headers of the best chain are `l`. -/
structure SwitchPlan (G : Program) (C : CoinView) (S : Given) (W : Word → Word)
    (status : List (Word × Nat)) (c : CoinState) (l : List BlockHeader) (vs ws : List Word)
    (xs ys F : List BtcLean.Block) : Prop where
  /-- The blocks to detach. -/
  down : Downward G C S c.stored vs xs F
  /-- The blocks to attach. -/
  up : Upward G C S c.stored ws ys F
  /-- The best chain. -/
  chain : c.chain = xs ++ F
  /-- Its headers. -/
  tip : l = (C.after c.chain).headers
  /-- There is a block to detach. -/
  old : xs ≠ []
  /-- There is a block to attach. -/
  new : ys ≠ []
  /-- The genesis block is not on the branch. -/
  start : ∀ B ∈ ys, B.header.hash ≠ C.params.genesis.header.hash
  /-- The coin cache fits to the best chain. -/
  settled : c.ahead = none
  /-- The status bytes of the branch belong to the storage. -/
  known : ∀ v ∈ ws, (v + 112#64, 1) ∈ status
  /-- A block with the bit for valid blocks has passed all checks. -/
  valid : ∀ (j : Nat) (v : Word) (B : BtcLean.Block), ws[j]? = some v → ys[j]? = some B →
    W v &&& 2#64 ≠ 0#64 → C.accepts (C.after ((ys.take j).reverse ++ F)) B ∧
      C.exist (C.after ((ys.take j).reverse ++ F)) B
  /-- The best chain is not too long for the arrays. -/
  few : 24 * vs.length ≤ 2 ^ 32
  /-- The branch is not either. -/
  few' : 8 * ws.length ≤ 2 ^ 32

variable {G : Program} {C : CoinView} {S : Given} {W : Word → Word} {status : List (Word × Nat)}
  {c : CoinState} {l : List BlockHeader} {vs ws : List Word} {xs ys F : List BtcLean.Block}

/-- Each block to detach has a node. -/
theorem SwitchPlan.one (h : SwitchPlan G C S W status c l vs ws xs ys F) :
    vs.length = xs.length := h.down.1

/-- Each block to attach has a node. -/
theorem SwitchPlan.two (h : SwitchPlan G C S W status c l vs ws xs ys F) :
    ws.length = ys.length := h.up.1

/-- The first node to detach is the tip. -/
theorem SwitchPlan.first (h : SwitchPlan G C S W status c l vs ws xs ys F) :
    ∃ v, vs.head? = some v ∧ ChainAt G S v l := by
  obtain ⟨B, xs, rfl⟩ := List.exists_cons_of_ne_nil h.old
  have one := h.one
  obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one one
  refine ⟨v, rfl, ?_⟩
  rw [h.tip, h.chain]
  exact (h.down.2 0 v B rfl rfl).node

/-- The last node to detach comes behind the fork. -/
theorem SwitchPlan.last (h : SwitchPlan G C S W status c l vs ws xs ys F) :
    ∃ v x, vs.getLast? = some v ∧ ChainAt G S v (x :: (C.after F).headers) := by
  have pos := List.length_pos_iff.mpr h.old
  have one := h.one
  have at_ : vs[vs.length - 1]? = some vs[vs.length - 1] := List.getElem?_eq_getElem (by omega)
  have at' : xs[vs.length - 1]? = some xs[vs.length - 1] := List.getElem?_eq_getElem (by omega)
  have node := (h.down.2 _ _ _ at_ at').node
  rw [List.drop_eq_nil_of_le (by omega)] at node
  exact ⟨_, _, by rw [List.getLast?_eq_getElem?, at_], node⟩

/-- The first node to attach comes behind the fork as well. -/
theorem SwitchPlan.next (h : SwitchPlan G C S W status c l vs ws xs ys F) :
    ∃ w x, ws.head? = some w ∧ ChainAt G S w (x :: (C.after F).headers) := by
  obtain ⟨B, ys, rfl⟩ := List.exists_cons_of_ne_nil h.new
  have two := h.two
  obtain ⟨w, ws, rfl⟩ := List.exists_cons_of_length_eq_add_one two
  exact ⟨w, _, rfl, (h.up.2 0 w B rfl rfl).node⟩

end BtcLean.Impl.ISA.RV64.Chain
