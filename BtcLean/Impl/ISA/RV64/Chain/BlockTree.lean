import BtcLean.Impl.ISA.RV64.Chain.ChainChoice
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeView

/-!
  # The nodes in btcd's block index

  The index has a node for each known header. The database has the blocks of some of them, and
  bit 0 of the status says so. The database gets a block only if it has the block before it, so
  each of its blocks is the last one of a chain of blocks in the database.

  Checked claims:
  * `KnownAt.grow`: more nodes, more blocks and more inputs keep a chain.
  * `BlockTree.stored_head`: the last block of a chain has the hash of its node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Go

/-- The hash of the genesis block. -/
def firstHash (C : CoinView) : Hash256 := C.params.genesis.header.hash

/-- The node of the header with the hash `K` is at `f (hashKey K)`, and its chain has the headers
`T K`. The status bytes of the nodes are in `ks`, and `W` has their values. The database has the
blocks `stored`. -/
structure BlockTree (G : Program) (C : CoinView) (S : Given) (ks : List (Word × Nat))
    (stored : Hash256 → Option BtcLean.Block) (f : List (BitVec 8) → Word)
    (T : Hash256 → List BlockHeader) (W : Word → Word) : Prop where
  /-- The nodes and their chains. -/
  chain : ∀ K, ChainAt G S (f (hashKey K)) (T K)
  /-- The parent of a node is the node of the previous header. -/
  link : ∀ K x y l, T K = x :: y :: l →
    readLE S.start (f (hashKey K)) 8 = f (hashKey x.prevBlockHash)
  /-- The chains form a tree. -/
  heads : HeaderTree (headerParams C.pow C.params) T
  /-- Each node has a status byte. -/
  status : ∀ K, T K ≠ [] → (f (hashKey K) + 112#64, 1) ∈ ks
  /-- There are no other status bytes. -/
  only : ∀ r ∈ ks, ∃ K, T K ≠ [] ∧ r = (f (hashKey K) + 112#64, 1)
  /-- The database has the genesis block. -/
  root : stored (firstHash C) ≠ none
  /-- A block in the database belongs to a chain of blocks in the database. -/
  known : ∀ K, stored K ≠ none → ∃ bs, KnownAt G C S ks stored (f (hashKey (firstHash C)))
    (f (hashKey K)) bs ∧ T K = (C.after bs).headers
  /-- Bit 0 of the status says that the database has the block. -/
  data : ∀ K, T K ≠ [] → (W (f (hashKey K)) &&& 1#64 ≠ 0#64 ↔ stored K ≠ none)
  /-- The other blocks have no bit for valid blocks or failed checks. -/
  plain : ∀ K, T K ≠ [] → stored K = none → W (f (hashKey K)) &&& 14#64 = 0#64

variable {G : Program} {C : CoinView} {S S' : Given} {ks ks' : List (Word × Nat)}
  {stored stored' : Hash256 → Option BtcLean.Block} {f f' : List (BitVec 8) → Word}
  {T T' : Hash256 → List BlockHeader} {W W' : Word → Word} {g x y : Word}
  {bs bs' : List BtcLean.Block} {K K' : Hash256}

/-- More nodes, more blocks and more inputs keep a chain. -/
theorem KnownAt.grow (known : KnownAt G C S ks stored g x bs) (e : Extends S S')
    (sub : ∀ r ∈ ks, r ∈ ks') (more : ∀ K B, stored K = some B → stored' K = some B) :
    KnownAt G C S' ks' stored' g x bs where
  chain := e.chain known.chain
  base := (e.back known.chain (by rw [after_length]; omega)).trans known.base
  status j le := by
    rw [e.back known.chain (by rw [after_length]; omega)]
    exact sub _ (known.status j le)
  block j B at_ := by
    obtain ⟨passes, link, one, start⟩ := known.block j B at_
    exact ⟨passes, link, more _ _ one, start⟩

/-- The headers of a chain have the hash of its node first. -/
theorem KnownAt.head_hash (known : KnownAt G C S ks stored g x bs) {h : BlockHeader}
    {l : List BlockHeader} (chain : ChainAt G S x (h :: l)) :
    (C.after bs).headers.head?.map BlockHeader.hash = some h.hash := by
  obtain ⟨h', l', eq, -⟩ := after_cons C bs
  have one := known.chain
  rw [eq] at one ⊢
  exact congrArg some (same_hash one chain)

/-- The last block of a chain is a block in the database, or the chain is empty. -/
theorem KnownAt.head_stored (known : KnownAt G C S ks stored g x bs)
    (hash : (C.after bs).headers.head?.map BlockHeader.hash = some K) :
    bs = [] ∧ K = firstHash C ∨ ∃ B l, bs = B :: l ∧ B.header.hash = K ∧ stored K = some B ∧
      K ≠ firstHash C := by
  cases bs with
  | nil => exact .inl ⟨rfl, (Option.some.inj hash).symm⟩
  | cons B l =>
    have eq : B.header.hash = K := Option.some.inj hash
    have one := known.block 0 B rfl
    exact .inr ⟨B, l, rfl, eq, eq ▸ one.stored, eq ▸ one.start⟩

/-- A known header has a node with its hash. -/
theorem BlockTree.head (tree : BlockTree G C S ks stored f T W) (some : T K ≠ []) :
    ∃ h l, T K = h :: l ∧ h.hash = K ∧ ChainAt G S (f (hashKey K)) (h :: l) := by
  obtain ⟨h, l, eq⟩ := List.exists_cons_of_ne_nil some
  exact ⟨h, l, eq, tree.heads.hash K h l eq, eq ▸ tree.chain K⟩

/-- The index has the headers of all blocks in the database. -/
theorem BlockTree.header (tree : BlockTree G C S ks stored f T W) (one : stored K ≠ none) :
    T K ≠ [] := by
  obtain ⟨bs, -, eq⟩ := tree.known K one
  obtain ⟨h, l, eq', -⟩ := after_cons C bs
  rw [eq, eq']
  exact List.cons_ne_nil _ _

/-- Two known headers do not share a node. -/
theorem BlockTree.injective (tree : BlockTree G C S ks stored f T W) (some : T K ≠ [])
    (some' : T K' ≠ []) (same : f (hashKey K) = f (hashKey K')) : K = K' := by
  obtain ⟨h, l, -, hash, one⟩ := tree.head some
  obtain ⟨h', l', -, hash', two⟩ := tree.head some'
  rw [same] at one
  rw [← hash, ← hash', same_hash one two]

/-- A chain of blocks in the database ends with a block in the database. -/
theorem BlockTree.stored_head (tree : BlockTree G C S ks stored f T W) (some : T K ≠ [])
    (known : KnownAt G C S ks stored g (f (hashKey K)) bs) : stored K ≠ none := by
  obtain ⟨h, l, -, hash, one⟩ := tree.head some
  rcases known.head_stored (hash ▸ known.head_hash one) with ⟨-, rfl⟩ | ⟨B, l, -, -, eq, -⟩
  · exact tree.root
  · rw [eq]
    exact Option.some_ne_none B

end BtcLean.Impl.ISA.RV64.Chain
