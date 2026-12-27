import BtcLean.Impl.ISA.RV64.Chain.BestIndex
import BtcLean.Impl.ISA.RV64.Chain.BlockTree
import BtcLean.Impl.ISA.RV64.Chain.ChainChoice
import BtcLean.Impl.ISA.RV64.Chain.CoinLibrary
import BtcLean.Impl.ISA.RV64.Chain.HoldOwn

/-!
  # The blocks that btcd knows

  This is the state between two calls: the block index, the view of the best chain, the coins and
  the blocks in the database.

  Checked claims:
  * `BlockTree.less`: more inputs give no new chain.
  * `BlockTree.lift`, `ChainChoice.lift`, `BlocksAt.lift`: more inputs keep the state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The BlockChain at `b` has its index at `i` and the view of the best chain at `v`. The best
chain ends at the node `t`. The index has the `k` headers `T`, whose nodes are at `f`. -/
structure BlocksAt (G : Program) (V : IndexView) (C : CoinView) (S : Given) (m : Memory)
    (b i v : Word) (s : BestStore) (t : Word) (c : CoinState) (W : Word → Word)
    (f : List (BitVec 8) → Word) (T : Hash256 → List BlockHeader) (ms : List (Word × Nat))
    (k : Nat) : Prop where
  /-- The index and the view. -/
  index : BestIndex G V S m i v s t (C.after c.chain).headers W
  /-- The coins. -/
  coins : C.holds S m b s.coins c
  /-- They belong to the best chain. -/
  settled : c.ahead = none
  /-- No function changes the pointer to the map of the index. -/
  own : Within S.I (i + 48#64, 8)
  /-- The map has the nodes. -/
  nodes : V.nodes m (S.data (i + 48#64)) ms f k
  /-- It is not on the stack. -/
  off : ∀ r ∈ ms, Off G r
  /-- It does not meet the storage. -/
  far : ∀ r ∈ ms, Away r s.ranges
  /-- The nodes form a tree. -/
  tree : BlockTree G C S s.status c.stored f T W
  /-- The best chain is the first choice. -/
  choice : ChainChoice G C S s.status c.stored (f (hashKey (firstHash C))) W 0#64 t c.chain

variable {G : Program} {V : IndexView} {C : CoinView} {S S' : Given} {m : Memory}
  {b i v t x y : Word} {s : BestStore} {c : CoinState} {W : Word → Word}
  {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {ms ks : List (Word × Nat)}
  {k : Nat} {stored : Hash256 → Option BtcLean.Block} {bs cs : List BtcLean.Block}

/-- More inputs give no new chain. -/
theorem BlockTree.less (tree : BlockTree G C S ks stored f T W) (e : Extends S S')
    (known : KnownAt G C S' ks stored (f (hashKey (firstHash C))) x bs) :
    KnownAt G C S ks stored (f (hashKey (firstHash C))) x bs := by
  obtain ⟨K, some, eq⟩ := tree.only _ (known.status 0 (Nat.zero_le _))
  obtain rfl : x = f (hashKey K) := by
    have := (Prod.mk.inj eq).1
    change x + 112#64 = _ at this
    bv_omega
  obtain ⟨h, l, -, hash, chain⟩ := tree.head some
  have have_ : stored K ≠ none := by
    rcases known.head_stored (hash ▸ known.head_hash (e.chain chain)) with
      ⟨-, rfl⟩ | ⟨B', l', -, -, one, -⟩
    · exact tree.root
    · rw [one]
      exact Option.some_ne_none B'
  obtain ⟨bs', one, -⟩ := tree.known K have_
  exact (one.grow e (fun _ => id) fun _ _ => id).unique known ▸ one

/-- More inputs keep the tree. -/
theorem BlockTree.lift (tree : BlockTree G C S ks stored f T W) (e : Extends S S') :
    BlockTree G C S' ks stored f T W :=
  { tree with
    chain := fun K => e.chain (tree.chain K)
    link := fun K x y l eq => by
      obtain ⟨h, r, -, -, node⟩ := tree.head (K := K) (by rw [eq]; exact List.cons_ne_nil _ _)
      rw [e.read (node.1.own.part (by region)), tree.link K x y l eq]
    known := fun K one => by
      obtain ⟨bs, known, same⟩ := tree.known K one
      exact ⟨bs, known.grow e (fun _ => id) fun _ _ => id, same⟩ }

/-- More inputs keep the choice. -/
theorem ChainChoice.lift
    (h : ChainChoice G C S ks stored (f (hashKey (firstHash C))) W y t cs)
    (tree : BlockTree G C S ks stored f T W) (e : Extends S S') :
    ChainChoice G C S' ks stored (f (hashKey (firstHash C))) W y t cs :=
  { h with
    tip := h.tip.grow e (fun _ => id) fun _ _ => id
    checked := fun x B bs known => h.checked x B bs (tree.less e known)
    failed := fun x bs known => h.failed x bs (tree.less e known)
    most := fun x bs known ne more => by
      have old := tree.less e known
      obtain ⟨j, le, bit⟩ := h.most x bs old ne more
      refine ⟨j, le, ?_⟩
      rwa [e.back old.chain (by rw [after_length]; omega)] }

/-- More inputs keep the state. -/
theorem BlocksAt.lift (h : BlocksAt G V C S m b i v s t c W f T ms k)
    (lib : CoinLibrary G V C b) (e : Extends S S') :
    BlocksAt G V C S' m b i v s t c W f T ms k :=
  { h with
    index := h.index.lift e
    coins := lib.extend h.coins e
    own := e.within h.own
    nodes := by
      rw [show S'.data (i + 48#64) = S.data (i + 48#64) from e.read h.own]
      exact h.nodes
    tree := h.tree.lift e
    choice := h.choice.lift h.tree e }

end BtcLean.Impl.ISA.RV64.Chain
