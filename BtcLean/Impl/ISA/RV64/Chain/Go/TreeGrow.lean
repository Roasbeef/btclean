import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderTree

/-!
  # A new node in the block index

  Checked claims:
  * `Extends.tree`: more inputs keep the tree of the known blocks.
  * `TreeAt.push`: the tree with one more block has a node for it.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open BtcLean.Impl.ISA.RV64.Chain

variable {G : Program} {S S' : Given} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {h : BlockHeader} {a : Word} {H : Hash256}
  {P : HeaderChainParams}

/-- A tree is a tree with more inputs. -/
theorem Extends.tree (e : Extends S S') (tree : TreeAt G S f T) : TreeAt G S' f T where
  chain H := e.chain (tree.chain H)
  status H some := e.within (tree.status H some)
  link H x y l eq := by
    have chain := tree.chain H
    rw [eq] at chain
    exact (e.read (chain.1.own.part (by region))).trans (tree.link H x y l eq)

/-- The status of a known block is the same. -/
theorem Extends.status (e : Extends S S') (tree : TreeAt G S f T) (some : T H ≠ []) :
    statusOf S' f H = statusOf S f H := e.read (tree.status H some)

/-- The address of another block is the same. -/
theorem node_of_ne (ne : H ≠ h.hash) : Function.update f (hashKey h.hash) a (hashKey H) =
    f (hashKey H) := Function.update_of_ne (fun eq => ne (hashKey_injective eq)) ..

/-- A new node for a new block on top of a known one. -/
theorem TreeAt.push (tree : TreeAt G S f T) (heads : HeaderTree P T) (new : T h.hash = [])
    (up : T h.prevBlockHash ≠ [])
    (chain : ChainAt G S a (h :: T h.prevBlockHash)) (own : Within S.I (a + 112#64, 1))
    (link : readLE S.start a 8 = f (hashKey h.prevBlockHash)) :
    TreeAt G S (Function.update f (hashKey h.hash) a) (growTree T h) := by
  have old {H} (some : T H ≠ []) : H ≠ h.hash := fun eq => some (eq ▸ new)
  constructor
  all_goals intro H; by_cases eq : H = h.hash
  · subst eq
    rwa [Function.update_self, growTree_self]
  · rw [node_of_ne eq, growTree_of_ne eq]
    exact tree.chain H
  · subst eq
    rw [Function.update_self]
    exact fun _ => own
  · rw [node_of_ne eq, growTree_of_ne eq]
    exact tree.status H
  · subst eq
    intro x y l eq
    rw [growTree_self] at eq
    obtain ⟨rfl, eq⟩ := List.cons.inj eq
    rw [Function.update_self, node_of_ne (old up)]
    exact link
  · intro x y l eq'
    rw [growTree_of_ne eq] at eq'
    rw [node_of_ne eq, node_of_ne (old (by simp [heads.link H x y l eq']))]
    exact tree.link H x y l eq'

end BtcLean.Impl.ISA.RV64.Go
