import BtcLean.Impl.ISA.RV64.Chain.Go.TreeAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderTree

/-!
  # Nodes and chains of a header tree in memory

  btcd compares the addresses of nodes. In a tree of headers this compares the
  chains that end with these nodes.

  Checked claims:
  * `TreeAt.injective`: two known blocks do not share a node.
  * `TreeAt.walk`: the steps along the parents reach the node of each block of
    a chain.
  * `TreeAt.same_root`: all chains start with the same node.
  * `TreeAt.same_chain`: two chains with the same last node are equal.
  * `TreeAt.on_chain`: a node is on a chain if and only if its own chain is the
    lower part of it.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open BtcLean.Impl.ISA.RV64.Chain

variable {G : Program} {S : Given} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader}
  {P : HeaderChainParams} {H H' : Hash256} {x y : BlockHeader} {l r : List BlockHeader} {a : Word}
  {k : Nat}

/-- The same node belongs to blocks with the same hash. -/
theorem same_hash (one : ChainAt G S a (x :: l)) (two : ChainAt G S a (y :: r)) :
    x.hash = y.hash := by
  refine Subtype.ext (List.ext_getElem (x.hash.2.trans y.hash.2.symm) fun j lt lt' => ?_)
  exact UInt8.toBitVec_inj.mp ((one.1.hash.value j lt).symm.trans (two.1.hash.value j lt'))

/-- Two known blocks do not share a node. -/
theorem TreeAt.injective (at_ : TreeAt G S f T) (tree : HeaderTree P T) (some : T H' ≠ [])
    (same : f (hashKey H) = f (hashKey H')) : H = H' := by
  have one := at_.chain H
  have two := at_.chain H'
  rw [same] at one
  have known : T H ≠ [] := one.nil_iff.not.mp (two.nil_iff.not.mpr some)
  obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil known
  obtain ⟨y, r, eq'⟩ := List.exists_cons_of_ne_nil some
  rw [eq] at one
  rw [eq'] at two
  rw [← tree.hash H x l eq, ← tree.hash H' y r eq', same_hash one two]

/-- The steps along the parents reach the node of each block of a chain. -/
theorem TreeAt.walk (at_ : TreeAt G S f T) (tree : HeaderTree P T) (eq : T H = l ++ x :: r) :
    back S (f (hashKey H)) l.length = f (hashKey x.hash) := by
  induction l generalizing H with
  | nil =>
    rw [List.nil_append] at eq
    rw [tree.hash H x r eq]
    rfl
  | cons y l ih =>
    rw [List.length_cons, back]
    cases l with
    | nil =>
      rw [at_.link H y x r eq]
      exact ih (tree.link H y x r eq)
    | cons z l =>
      rw [at_.link H y z (l ++ x :: r) eq]
      exact ih (tree.link H y z (l ++ x :: r) eq)

/-- Two chains of the tree have the same first block. -/
theorem TreeAt.same_root (at_ : TreeAt G S f T) (tree : HeaderTree P T) (some : T H ≠ [])
    (some' : T H' ≠ []) : back S (f (hashKey H)) ((T H).length - 1) =
      back S (f (hashKey H')) ((T H').length - 1) := by
  obtain ⟨_, l, eq⟩ := tree.last some
  obtain ⟨_, l', eq'⟩ := tree.last some'
  have one := at_.walk tree eq
  have two := at_.walk tree eq'
  rw [eq, eq', List.length_append, List.length_append]
  exact one.trans two.symm

/-- A chain with the node of a block of the tree is the chain of this block. -/
theorem TreeAt.same_chain (at_ : TreeAt G S f T) (tree : HeaderTree P T) (eq : T H = x :: l)
    (k : Nat) (lt : k < (T H').length)
    (same : back S (f (hashKey H')) k = f (hashKey H)) : T H = (T H').drop k := by
  have chain := (at_.chain H').drop lt.le
  have own := at_.chain H
  rw [same] at chain
  obtain ⟨y, r, eq'⟩ := List.exists_cons_of_ne_nil (l := (T H').drop k) (by simpa using lt)
  rw [eq'] at chain ⊢
  rw [eq] at own
  have hash := same_hash own chain
  rw [tree.hash H x l eq] at hash
  rw [hash]
  exact tree.suffix (l := (T H').take k) (by rw [← eq', List.take_append_drop])

/-- The node of a block is on a chain if and only if the chain of the block is
its lower part. -/
theorem TreeAt.on_chain (at_ : TreeAt G S f T) (tree : HeaderTree P T) (eq : T H = x :: l) :
    (l.length < (T H').length ∧
      back S (f (hashKey H')) ((T H').length - 1 - l.length) = f (hashKey H)) ↔
        T H <:+ T H' := by
  constructor
  · rintro ⟨lt, same⟩
    rw [at_.same_chain tree eq _ (by omega) same]
    exact List.drop_suffix _ _
  · rintro ⟨r, whole⟩
    rw [eq] at whole
    have step := at_.walk tree whole.symm
    have size := congrArg List.length whole
    simp only [List.length_append, List.length_cons] at size
    rw [tree.hash H x l eq] at step
    refine ⟨by omega, ?_⟩
    rwa [show (T H').length - 1 - l.length = r.length by omega]

end BtcLean.Impl.ISA.RV64.Go
