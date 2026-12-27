import BtcLean.Impl.ISA.RV64.Chain.BlockTree

/-!
  # A new block in btcd's block index

  The database gets the block `B`. The index has a new node for it, or a node that has had only
  the header so far. The block before `B` is in the database.

  Checked claims:
  * `BlockJoins.known`: the new block is the last one of a chain.
  * `BlockJoins.old`: there are no other new chains.
  * `BlockJoins.rules`: the index keeps its rules.
  * `BlockJoins.choice`: the best chain is the first choice among all chains except the new one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go

/-- The index `f`, `T`, `ks`, `W` changes to `f'`, `T'`, `ks'`, `W'`. The node of the new block
is at `a`. -/
structure BlockJoins (G : Program) (S S' : Given) (ks ks' : List (Word × Nat))
    (P : HeaderChainParams) (f f' : List (BitVec 8) → Word) (T T' : Hash256 → List BlockHeader)
    (W W' : Word → Word) (h : BlockHeader) (a : Word) : Prop where
  /-- There are more inputs. -/
  inputs : Extends S S'
  /-- There are more status bytes. -/
  more : ∀ r ∈ ks, r ∈ ks'
  /-- The only new one is that of the node. -/
  less : ∀ r ∈ ks', r ∈ ks ∨ r = (a + 112#64, 1)
  /-- The node has a status byte. -/
  mine : (a + 112#64, 1) ∈ ks'
  /-- The chain of the node. -/
  chain : ChainAt G S' a (h :: T h.prevBlockHash)
  /-- Its parent. -/
  link : readLE S'.start a 8 = f (hashKey h.prevBlockHash)
  /-- The index has the node. -/
  node : f' (hashKey h.hash) = a
  /-- The other nodes are the same. -/
  nodes : ∀ K ≠ h.hash, f' (hashKey K) = f (hashKey K)
  /-- The headers of the new chain. -/
  head : T' h.hash = h :: T h.prevBlockHash
  /-- The other headers are the same. -/
  heads : ∀ K ≠ h.hash, T' K = T K
  /-- The headers form a tree. -/
  forest : HeaderTree P T'
  /-- A header that the index has already keeps its node. -/
  kept : T h.hash ≠ [] → f (hashKey h.hash) = a
  /-- No other header has this node. -/
  apart : ∀ K ≠ h.hash, T K ≠ [] → f (hashKey K) ≠ a
  /-- The status says that the database has the block. -/
  data : W' a &&& 1#64 ≠ 0#64
  /-- It has no other bits for the block. -/
  plain : W' a &&& 14#64 = 0#64
  /-- The status of the other nodes is the same. -/
  same : ∀ x ≠ a, W' x = W x

variable {G : Program} {C : CoinView} {S S' : Given} {ks ks' : List (Word × Nat)}
  {stored : Hash256 → Option BtcLean.Block} {f f' : List (BitVec 8) → Word}
  {T T' : Hash256 → List BlockHeader} {W W' : Word → Word} {x a t : Word}
  {bs bs' cs : List BtcLean.Block} {B : BtcLean.Block}

section

variable (joins : BlockJoins G S S' ks ks' (headerParams C.pow C.params) f f' T T' W W' B.header a)
  (tree : BlockTree G C S ks stored f T W) (new : stored B.header.hash = none)
include joins tree new

omit joins tree in
/-- The database has the other blocks still. -/
private theorem still_stored (K : Hash256) (B' : BtcLean.Block) (one : stored K = some B') :
    Function.update stored B.header.hash (some B) K = some B' := by
  rw [Function.update_of_ne (fun eq => by rw [eq, new] at one; cases one)]
  exact one

omit joins in
/-- The genesis block is not the new one. -/
private theorem first_ne : firstHash C ≠ B.header.hash := fun eq => tree.root (eq ▸ new)

/-- The old chains stay. -/
theorem BlockJoins.grow (known : KnownAt G C S ks stored (f (hashKey (firstHash C))) x bs) :
    KnownAt G C S' ks' (Function.update stored B.header.hash (some B))
      (f' (hashKey (firstHash C))) x bs := by
  rw [joins.nodes _ (first_ne tree new)]
  exact known.grow joins.inputs joins.more (still_stored new)

/-- The node of the new block has no chain in the database before. -/
theorem BlockJoins.fresh (known : KnownAt G C S ks stored (f (hashKey (firstHash C))) x bs) :
    x ≠ a := by
  rintro rfl
  obtain ⟨K, some, eq⟩ := tree.only _ (known.status 0 (Nat.zero_le _))
  obtain rfl : x = f (hashKey K) := by
    have := (Prod.mk.inj eq).1
    change x + 112#64 = _ at this
    bv_omega
  by_cases one : K = B.header.hash
  · exact tree.stored_head some known (one ▸ new)
  · exact joins.apart K one some rfl

/-- The new block is the last one of a chain. -/
theorem BlockJoins.known
    (parent : KnownAt G C S ks stored (f (hashKey (firstHash C)))
      (f (hashKey B.header.prevBlockHash)) bs)
    (same : T B.header.prevBlockHash = (C.after bs).headers)
    (passes : BlockPasses C.pow C.params (C.after bs) B) :
    KnownAt G C S' ks' (Function.update stored B.header.hash (some B))
      (f' (hashKey (firstHash C))) a (B :: bs) := by
  have below := joins.grow tree new parent
  have up (j : Nat) : back S' a (j + 1) = back S' (f (hashKey B.header.prevBlockHash)) j := by
    rw [back, joins.link]
  refine ⟨?_, (up _).trans below.base, fun j le => ?_, fun j B' at_ => ?_⟩
  · have := joins.chain
    rw [same] at this
    exact this
  · cases j with
    | zero => exact joins.mine
    | succ j =>
      rw [up]
      exact below.status j (by rw [List.length_cons] at le; omega)
  · cases j with
    | zero =>
      obtain rfl := Option.some.inj at_
      refine ⟨passes, ?_, Function.update_self .., fun eq => first_ne tree new eq.symm⟩
      obtain ⟨h, l, eq, -⟩ := after_cons C bs
      change (C.after bs).headers.head?.map BlockHeader.hash = _
      rw [eq] at same ⊢
      exact congrArg some (tree.heads.hash _ h l same)
    | succ j => exact below.block j B' at_

/-- There are no other new chains. -/
theorem BlockJoins.old (ne : x ≠ a)
    (known : KnownAt G C S' ks' (Function.update stored B.header.hash (some B))
      (f' (hashKey (firstHash C))) x bs) :
    KnownAt G C S ks stored (f (hashKey (firstHash C))) x bs := by
  have mem : (x + 112#64, 1) ∈ ks := (joins.less _ (known.status 0 (Nat.zero_le _))).resolve_right
    fun eq => ne (by
      have := (Prod.mk.inj eq).1
      change x + 112#64 = _ at this
      bv_omega)
  obtain ⟨K, some, eq⟩ := tree.only _ mem
  obtain rfl : x = f (hashKey K) := by
    have := (Prod.mk.inj eq).1
    bv_omega
  obtain ⟨h, l, -, hash, chain⟩ := tree.head some
  have have_ : stored K ≠ none := by
    rcases known.head_stored (hash ▸ known.head_hash (joins.inputs.chain chain)) with
      ⟨-, rfl⟩ | ⟨B', l', -, -, one, -⟩
    · exact tree.root
    · by_cases eq : K = B.header.hash
      · obtain rfl := eq
        exact absurd (joins.kept some) ne
      · rw [Function.update_of_ne eq] at one
        rw [one]
        exact Option.some_ne_none B'
  obtain ⟨bs', one, -⟩ := tree.known K have_
  exact (joins.grow tree new one).unique known ▸ one

/-- The index keeps its rules. -/
theorem BlockJoins.rules
    (parent : KnownAt G C S ks stored (f (hashKey (firstHash C)))
      (f (hashKey B.header.prevBlockHash)) bs)
    (same : T B.header.prevBlockHash = (C.after bs).headers)
    (passes : BlockPasses C.pow C.params (C.after bs) B) :
    BlockTree G C S' ks' (Function.update stored B.header.hash (some B)) f' T' W' where
  chain K := by
    by_cases eq : K = B.header.hash
    · rw [eq, joins.node, joins.head]
      exact joins.chain
    · rw [joins.nodes K eq, joins.heads K eq]
      exact joins.inputs.chain (tree.chain K)
  link K x y l eq := by
    have same' {K : Hash256} (some : T K ≠ []) : f' (hashKey K) = f (hashKey K) := by
      by_cases eq : K = B.header.hash
      · rw [eq, joins.node, joins.kept (eq ▸ some)]
      · exact joins.nodes K eq
    by_cases eq' : K = B.header.hash
    · rw [eq', joins.head] at eq
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      rw [eq', joins.node, joins.link, same' (by rw [rest]; exact List.cons_ne_nil _ _)]
    · rw [joins.heads K eq'] at eq
      obtain ⟨h, r, -, -, node⟩ := tree.head (K := K) (by rw [eq]; exact List.cons_ne_nil _ _)
      rw [joins.nodes K eq', joins.inputs.read (node.1.own.part (by region)), tree.link K x y l eq,
        same' (by rw [tree.heads.link K x y l eq]; exact List.cons_ne_nil _ _)]
  heads := joins.forest
  status K some := by
    by_cases eq : K = B.header.hash
    · rw [eq, joins.node]
      exact joins.mine
    · rw [joins.heads K eq] at some
      rw [joins.nodes K eq]
      exact joins.more _ (tree.status K some)
  only r mem := by
    rcases joins.less r mem with old | rfl
    · obtain ⟨K, some, rfl⟩ := tree.only r old
      by_cases eq : K = B.header.hash
      · refine ⟨B.header.hash, by rw [joins.head]; exact List.cons_ne_nil _ _, ?_⟩
        rw [joins.node, eq, joins.kept (eq ▸ some)]
      · exact ⟨K, by rwa [joins.heads K eq], by rw [joins.nodes K eq]⟩
    · exact ⟨B.header.hash, by rw [joins.head]; exact List.cons_ne_nil _ _, by rw [joins.node]⟩
  root := by
    rw [Function.update_of_ne (first_ne tree new)]
    exact tree.root
  known K one := by
    by_cases eq : K = B.header.hash
    · refine ⟨B :: bs, ?_, ?_⟩
      · rw [eq, joins.node]
        exact joins.known tree new parent same passes
      · rw [eq, joins.head, same]
        rfl
    · rw [Function.update_of_ne eq] at one
      obtain ⟨bs', known, same'⟩ := tree.known K one
      refine ⟨bs', ?_, by rw [joins.heads K eq, same']⟩
      have := joins.grow tree new known
      rwa [← joins.nodes K eq] at this
  data K some := by
    by_cases eq : K = B.header.hash
    · rw [eq, joins.node, Function.update_self]
      exact ⟨fun _ => Option.some_ne_none B, fun _ => joins.data⟩
    · rw [joins.heads K eq] at some
      rw [joins.nodes K eq, joins.same _ (joins.apart K eq some), Function.update_of_ne eq]
      exact tree.data K some
  plain K some one := by
    by_cases eq : K = B.header.hash
    · rw [eq, Function.update_self] at one
      cases one
    · rw [joins.heads K eq] at some
      rw [Function.update_of_ne eq] at one
      rw [joins.nodes K eq, joins.same _ (joins.apart K eq some)]
      exact tree.plain K some one

/-- The best chain is the first choice among all chains except the new one. -/
theorem BlockJoins.choice
    (h : ChainChoice G C S ks stored (f (hashKey (firstHash C))) W 0#64 t cs) :
    ChainChoice G C S' ks' (Function.update stored B.header.hash (some B))
      (f' (hashKey (firstHash C))) W' a t cs where
  tip := joins.grow tree new h.tip
  root := still_stored new _ _ h.root
  valid := h.valid
  checked x B' bs' known bit := by
    by_cases eq : x = a
    · refine absurd ?_ bit
      have := joins.plain
      rw [eq]
      generalize W' a = w at this
      bv_decide
    · rw [joins.same x eq] at bit
      exact h.checked x B' bs' (joins.old tree new eq known) bit
  failed x bs' known bit := by
    by_cases eq : x = a
    · refine absurd ?_ bit
      have := joins.plain
      rw [eq]
      generalize W' a = w at this
      bv_decide
    · rw [joins.same x eq] at bit
      exact h.failed x bs' (joins.old tree new eq known) bit
  most x bs' known ne more := by
    have old := joins.old tree new ne known
    obtain ⟨j, le, bit⟩ := h.most x bs' old (old.chain.nil_iff.not.mpr (by
      obtain ⟨y, l, eq, -⟩ := after_cons C bs'
      rw [eq]
      exact List.cons_ne_nil _ _)) more
    refine ⟨j, le, ?_⟩
    rw [joins.inputs.back old.chain (by rw [after_length]; omega),
      joins.same _ (joins.fresh tree new (old.drop le))]
    exact bit

end

end BtcLean.Impl.ISA.RV64.Chain
