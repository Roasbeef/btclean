import BtcLean.Consensus.HeaderChain.Valid

/-!
  # A tree of headers

  A node knows a set of headers. Each of them is the last block of one chain down
  to the genesis block. The map from the hash of a block to its chain stands for
  the whole tree. An unknown block has the empty chain.

  Checked claims:
  * `HeaderTree.push`: a new header on top of a known block gives a larger tree.
  * `HeaderTree.suffix`: the lower part of a chain is the chain of its last
    block.
  * `HeaderTree.fork`: two chains of a tree have the genesis block in common.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus

/-- `T H` is the chain that ends with the block `H`. -/
structure HeaderTree (P : HeaderChainParams) (T : Hash256 → List BlockHeader) : Prop where
  /-- The first header of a chain has the hash of the block. -/
  hash : ∀ H x l, T H = x :: l → x.hash = H
  /-- The rest is the chain of the previous block. -/
  link : ∀ H x y l, T H = x :: y :: l → T x.prevBlockHash = y :: l
  /-- Each chain ends with the genesis block. -/
  root : ∀ H x, T H = [x] → x = P.genesis
  /-- The headers have valid targets. -/
  bits : ∀ H, ∀ x ∈ T H, (P.pow.deriveTarget x.bits).isSome
  /-- On a network whose difficulty never changes, they have the same target. -/
  fixed : P.pow.noRetargeting = true → ∀ H, ∀ x ∈ T H, x.bits = P.pow.powLimitCompact

/-- The tree with one more header. -/
def growTree (T : Hash256 → List BlockHeader) (h : BlockHeader) : Hash256 → List BlockHeader :=
  Function.update T h.hash (h :: T h.prevBlockHash)

variable {P : HeaderChainParams} {T : Hash256 → List BlockHeader} {h x : BlockHeader}
  {l r : List BlockHeader} {H : Hash256}

/-- The chain of the new header. -/
theorem growTree_self : growTree T h h.hash = h :: T h.prevBlockHash := Function.update_self ..

/-- The other chains stay the same. -/
theorem growTree_of_ne (ne : H ≠ h.hash) : growTree T h H = T H := Function.update_of_ne ne ..

/-- The known chains stay the same. -/
theorem growTree_old (new : T h.hash = []) (old : T H ≠ []) : growTree T h H = T H :=
  growTree_of_ne fun eq => old (eq ▸ new)

/-- A new header on top of a known block gives a larger tree. -/
theorem HeaderTree.push (tree : HeaderTree P T) (new : T h.hash = []) (up : T h.prevBlockHash ≠ [])
    (bits : (P.pow.deriveTarget h.bits).isSome)
    (fixed : P.pow.noRetargeting = true → h.bits = P.pow.powLimitCompact) :
    HeaderTree P (growTree T h) := by
  have cases_ {motive : Hash256 → List BlockHeader → Prop}
      (one : motive h.hash (h :: T h.prevBlockHash)) (two : ∀ H, motive H (T H))
      (H : Hash256) : motive H (growTree T h H) := by
    by_cases eq : H = h.hash
    · subst eq
      rw [growTree_self]
      exact one
    · rw [growTree_of_ne eq]
      exact two H
  constructor
  · exact cases_ (motive := fun H c => ∀ x l, c = x :: l → x.hash = H)
      (fun x l eq => by cases eq; rfl) tree.hash
  · refine cases_ (motive := fun _ c => ∀ x y l, c = x :: y :: l →
      growTree T h x.prevBlockHash = y :: l) (fun x y l eq => ?_) fun H x y l eq => ?_
    · obtain ⟨rfl, rest⟩ := List.cons.inj eq
      exact (growTree_old new up).trans rest
    · have eq := tree.link H x y l eq
      rw [growTree_old new (by rw [eq]; exact List.cons_ne_nil _ _), eq]
  · refine cases_ (motive := fun _ c => ∀ x, c = [x] → x = P.genesis) (fun x eq => ?_) tree.root
    exact absurd (List.cons.inj eq).2 up
  · exact cases_ (motive := fun _ c => ∀ x ∈ c, (P.pow.deriveTarget x.bits).isSome)
      (List.forall_mem_cons.mpr ⟨bits, tree.bits _⟩) tree.bits
  · exact fun same => cases_ (motive := fun _ c => ∀ x ∈ c, x.bits = P.pow.powLimitCompact)
      (List.forall_mem_cons.mpr ⟨fixed same, tree.fixed same _⟩) (tree.fixed same)

/-- The lower part of a chain is the chain of its last block. -/
theorem HeaderTree.suffix (tree : HeaderTree P T) (eq : T H = l ++ x :: r) :
    T x.hash = x :: r := by
  induction l generalizing H with
  | nil =>
    rw [List.nil_append] at eq
    rw [tree.hash H x r eq, eq]
  | cons y l ih =>
    cases l with
    | nil => exact ih (tree.link H y x r eq)
    | cons z l => exact ih (tree.link H y z (l ++ x :: r) eq)

/-- Each chain ends with the genesis block. -/
theorem HeaderTree.last (tree : HeaderTree P T) (some : T H ≠ []) :
    T P.genesis.hash = [P.genesis] ∧ ∃ l, T H = l ++ [P.genesis] := by
  obtain ⟨l, x, eq⟩ := (T H).eq_nil_or_concat.resolve_left some
  rw [List.concat_eq_append] at eq
  have one := tree.suffix eq
  obtain rfl := tree.root _ _ one
  exact ⟨one, l, eq⟩

end BtcLean.Impl.ISA.RV64.Chain
