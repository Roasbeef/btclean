import BtcLean.Impl.ISA.RV64.Chain.BestFlush
import BtcLean.Impl.ISA.RV64.Chain.BlockJoins
import BtcLean.Impl.ISA.RV64.Chain.HeaderGrown

/-!
  # The node of a new block in btcd's block index

  The index may have the header of a new block already. Then the block belongs to the node of this
  header. If not, then the block gets a new node.

  Checked claims:
  * `BlockPasses.grown`: the headers form a tree still.
  * `BlockJoins.of_new`: the block joins the index with a new node.
  * `BlockJoins.of_old`: the block joins the index with the node of its header.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go

variable {G : Program} {C : CoinView} {S S' : Given} {ks : List (Word × Nat)}
  {stored : Hash256 → Option BtcLean.Block} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {W : Word → Word} {a : Word} {st : ChainState}
  {B : BtcLean.Block} {h : BlockHeader}

/-- The header of a block that passes the checks makes the tree larger. -/
theorem BlockPasses.grown (passes : BlockPasses C.pow C.params st B)
    (tree : HeaderTree (headerParams C.pow C.params) T) (limit : C.pow.powLimit < 2 ^ 256)
    (same : T B.header.prevBlockHash = st.headers) (some : st.headers ≠ [])
    (new : T B.header.hash = []) :
    HeaderTree (headerParams C.pow C.params) (growTree T B.header) := by
  have pass : HeaderPass (headerParams C.pow C.params) false true true (fun _ => True)
      (fun _ _ => true) (fun _ => True) T (fun _ => 0#64) B.header := by
    refine ⟨same ▸ some, by decide, fun _ => by decide, ?_, .skip (same ▸ passes.header) rfl⟩
    have now := SanityVerdict.time (times := fun _ => True) B.header.time.toNat passes.work trivial
    rwa [ite_eq_right (by omega)] at now
  have grown := tree.grown pass limit fun _ => rfl
  rwa [treeWith, ite_eq_left new] at grown

variable (tree : BlockTree G C S ks stored f T W)
include tree

/-- The block joins the index with a new node. -/
theorem BlockJoins.of_new (inputs : Extends S S')
    (chain : ChainAt G S' a (h :: T h.prevBlockHash))
    (link : readLE S'.start a 8 = f (hashKey h.prevBlockHash)) (none : f (hashKey h.hash) = 0#64)
    (unused : (a + 112#64, 1) ∉ ks)
    (forest : HeaderTree (headerParams C.pow C.params) (growTree T h)) :
    BlockJoins G S S' ks ((a + 112#64, 1) :: ks) (headerParams C.pow C.params) f
      (Function.update f (hashKey h.hash) a) T (growTree T h) W
      (Function.update W a 17#64) h a where
  inputs := inputs
  more _ mem := .tail _ mem
  less _ mem := (List.mem_cons.mp mem).symm
  mine := .head _
  chain := chain
  link := link
  node := Function.update_self ..
  nodes K ne := Function.update_of_ne (fun eq => ne (hashKey_injective eq)) ..
  head := growTree_self
  heads K ne := growTree_of_ne ne
  forest := forest
  kept some := absurd ((tree.chain _).nil_iff.mp none) some
  apart K _ some eq := unused (eq ▸ tree.status K some)
  data := by
    rw [Function.update_self]
    decide
  plain := by
    rw [Function.update_self]
    decide
  same x ne := Function.update_of_ne ne ..

/-- The block joins the index with the node of its header. -/
theorem BlockJoins.of_old (some : T h.hash ≠ []) (up : T h.prevBlockHash ≠ [])
    (new : stored h.hash = none) (first : ∀ x l, T h.hash = x :: l → x = h) :
    BlockJoins G S S ks ks (headerParams C.pow C.params) f f T T W
      (withFlag W (f (hashKey h.hash)) 1#64) h (f (hashKey h.hash)) := by
  obtain ⟨x, l, eq, -, -⟩ := tree.head some
  obtain rfl := first x l eq
  obtain ⟨y, r, up⟩ := List.exists_cons_of_ne_nil up
  have rest : l = T x.prevBlockHash := by
    cases l with
    | nil =>
      rw [tree.heads.root _ x eq] at new
      exact absurd new tree.root
    | cons z l => exact (tree.heads.link _ x z l eq).symm
  subst rest
  have plain := tree.plain _ some new
  exact {
    inputs := ⟨fun _ => id, fun _ _ => rfl⟩
    more := fun _ => id
    less := fun _ => .inl
    mine := tree.status _ some
    chain := eq ▸ tree.chain _
    link := tree.link _ x y r (up ▸ eq)
    node := rfl
    nodes := fun _ _ => rfl
    head := eq
    heads := fun _ _ => rfl
    forest := tree.heads
    kept := fun _ => rfl
    apart := fun K ne some' eq => ne (tree.injective some' some eq)
    data := by
      rw [withFlag, Function.update_self]
      bv_decide
    plain := by
      rw [withFlag, Function.update_self]
      generalize W _ = w at plain ⊢
      bv_decide
    same := fun y ne => Function.update_of_ne ne .. }

end BtcLean.Impl.ISA.RV64.Chain
