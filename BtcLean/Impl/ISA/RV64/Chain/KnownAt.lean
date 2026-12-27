import BtcLean.Impl.ISA.RV64.Chain.Go.ChainNodes
import BtcLean.Impl.ISA.RV64.Chain.KnownBlock

/-!
  # A chain in btcd's block index

  Checked claims:
  * `KnownAt.drop`: the blocks below a known block are known, too.
  * `KnownAt.unique`: a node belongs to one chain of blocks.
  * `KnownAt.same`: two nodes with the same hash belong to the same chain of blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The node at `x` is the last one of the blocks `bs`. The first of them comes behind the
genesis block, whose node is at `g`. The function may change the status bytes of the nodes,
which are in `ks`. -/
structure KnownAt (G : Program) (C : CoinView) (S : Given) (ks : List (Word × Nat))
    (stored : Hash256 → Option BtcLean.Block) (g x : Word) (bs : List BtcLean.Block) : Prop where
  /-- The nodes. -/
  chain : ChainAt G S x (C.after bs).headers
  /-- The node of the genesis block. -/
  base : back S x bs.length = g
  /-- The status bytes. -/
  status : ∀ j ≤ bs.length, (back S x j + 112#64, 1) ∈ ks
  /-- The blocks. -/
  block : ∀ (j : Nat) (B : BtcLean.Block), bs[j]? = some B →
    KnownBlock C stored (C.after (bs.drop (j + 1))) B

variable {G : Program} {C : CoinView} {S : Given} {ks : List (Word × Nat)}
  {stored : Hash256 → Option BtcLean.Block} {g x y : Word} {bs bs' : List BtcLean.Block} {k : Nat}

/-- The blocks below a known block are known, too. -/
theorem KnownAt.drop (h : KnownAt G C S ks stored g x bs) (le : k ≤ bs.length) :
    KnownAt G C S ks stored g (back S x k) (bs.drop k) where
  chain := after_drop C le ▸ h.chain.drop (by rw [after_length]; omega)
  base := by rw [← back_add, List.length_drop, Nat.add_sub_cancel' le, h.base]
  status j low := by
    rw [List.length_drop] at low
    rw [← back_add]
    exact h.status (k + j) (by omega)
  block j B at_ := by
    rw [List.getElem?_drop] at at_
    rw [List.drop_drop]
    exact h.block (k + j) B at_

/-- The headers have a first one. -/
theorem after_cons (C : CoinView) (bs : List BtcLean.Block) :
    ∃ h l, (C.after bs).headers = h :: l ∧ l.length = bs.length := by
  have size := after_length C bs
  obtain ⟨h, l, eq⟩ := List.exists_cons_of_length_pos (l := (C.after bs).headers) (by omega)
  exact ⟨h, l, eq, by rw [eq, List.length_cons] at size; omega⟩

/-- Two nodes with the same hash belong to the same chain of blocks. -/
theorem KnownAt.same (one : KnownAt G C S ks stored g x bs) (two : KnownAt G C S ks stored g y bs')
    (hash : (C.after bs).headers.head?.map BlockHeader.hash =
      (C.after bs').headers.head?.map BlockHeader.hash) : bs = bs' :=
  known_unique one.block two.block hash

/-- A node belongs to one chain of blocks. -/
theorem KnownAt.unique (one : KnownAt G C S ks stored g x bs)
    (two : KnownAt G C S ks stored g x bs') : bs = bs' := by
  refine one.same two ?_
  obtain ⟨h, l, eq, -⟩ := after_cons C bs
  obtain ⟨h', l', eq', -⟩ := after_cons C bs'
  have node := one.chain
  have node' := two.chain
  rw [eq] at node ⊢
  rw [eq'] at node' ⊢
  refine congrArg some (Subtype.ext (List.ext_getElem ?_ fun j lt lt' => ?_))
  · exact h.hash.2.trans h'.hash.2.symm
  · exact UInt8.toBitVec_inj.mp ((node.1.hash.value j lt).symm.trans (node'.1.hash.value j lt'))

end BtcLean.Impl.ISA.RV64.Chain
