import BtcLean.Impl.ISA.RV64.Chain.Go.OrphanView
import BtcLean.Impl.ISA.RV64.Chain.Go.ParamsAt
import BtcLean.Impl.ISA.RV64.Chain.SaveLibrary

/-!
  # The functions of btcd for orphans

  The function ProcessBlock looks into the two maps of the orphan pool, and it adds a block whose
  parent is not known. Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The slice at `p` has the orphans of the pool `P` whose parent has the hash `K`. Either there
are none, or the first element points to an orphan. That structure is a part of the storage `os`
of the pool. -/
def OrphanSlice (G : Program) (os : List (Word × Nat)) (P : Orphans) (K : Hash256) (p : Word)
    (m : Memory) : Prop :=
  Shown G.p.readable 8 (p, 24) ∧
    ((readLE m (p + 8#64) 8 = 0#64 ∧
        ∀ K' x B, P K' = some (x, B) → B.header.prevBlockHash ≠ K) ∨
      ∃ (k : Nat) (K' : Hash256) (x : Word) (B : BtcLean.Block), 0 < k ∧ k < 2 ^ 63 ∧
        readLE m (p + 8#64) 8 = BitVec.ofNat 64 k ∧ Shown G.p.readable 8 (readLE m p 8, 8) ∧
        readLE m (readLE m p 8) 8 ≠ 0#64 ∧
        Shown G.p.readable 8 (readLE m (readLE m p 8) 8, 8) ∧
        (∃ u ∈ os, Part (readLE m (readLE m p 8) 8, 8) u) ∧
        readLE m (readLE m (readLE m p 8) 8) 8 = x ∧ P K' = some (x, B) ∧
        B.header.prevBlockHash = K)

/-- The functions for the orphans of the BlockChain at `b`. -/
structure OrphanLibrary (G : Program) (O : OrphanView) (b : Word) : Prop where
  /-- Only the ranges matter. -/
  same : ∀ {S m m' os P}, O.holds S m b os P → (∀ s ∈ os, Same s m m') → O.holds S m' b os P
  /-- There may be more inputs. -/
  extend : ∀ {S S' m os P}, O.holds S m b os P → Extends S S' → O.holds S' m b os P
  /-- `mapaccess2` says whether the pool has an orphan with the hash at X12. -/
  find : ∀ (S : Given) (r : Nat → Word) (m : Memory) (os : List (Word × Nat)) (P : Orphans)
      (K : Hash256),
    Ready G S r m [(r 2 + 8#64, 24)] os G.deep 0 → r 10 = 0x4ec4a0#64 →
    r 11 = S.data (b + 216#64) → Text G S (r 12) K.bytes → O.holds S m b os P →
    Leads G.p G.lib ⟨0x1d648#64, r, m⟩
      (Returned G ⟨0x1d648#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q _ =>
        q 11 = flagWord (P K).isSome)
  /-- `mapaccess1` returns the slice with the orphans that wait for the block with the hash at
  X12. -/
  wait : ∀ (S : Given) (r : Nat → Word) (m : Memory) (os : List (Word × Nat)) (P : Orphans)
      (K : Hash256),
    Ready G S r m [(r 2 + 8#64, 24)] os G.deep 0 → r 10 = 0x4ec520#64 →
    r 11 = S.data (b + 224#64) → Text G S (r 12) K.bytes → O.holds S m b os P →
    Leads G.p G.lib ⟨0x1d3d0#64, r, m⟩
      (Returned G ⟨0x1d3d0#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q heap =>
        OrphanSlice G os P K (q 10) heap)
  /-- `addOrphanBlock` adds the block at X11 to the pool. It may drop old orphans. -/
  add : ∀ (S : Given) (r : Nat → Word) (m : Memory) (x : Word) (bs : List Word)
      (hs os : List (Word × Nat)) (P : Orphans) (B : BtcLean.Block) (n : Nat),
    Ready G S r m [(r 2 + 8#64, 16)] (blockRanges x bs hs ++ os) O.deep O.cost →
    (∀ s ∈ blockRanges x bs hs ++ os, Able G S s) →
    Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16) → r 10 = b → r 11 = x →
    BlockBoxAt G S x B → BlockCells G S m hs x B n →
    (∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (x + 72#64) + BitVec.ofNat 64 (8 * i)))) →
    List.Forall₂ (Caches G m hs) bs B.txs.val → (blockRanges x bs []).Pairwise Apart →
    (∀ s ∈ blockRanges x bs [], Away s hs) → (∀ s ∈ blockRanges x bs hs, Away s os) →
    O.holds S m b os P → P B.header.hash = none → Linked G.p O.code m →
    Leads G.p G.lib ⟨0x2de340#64, r, m⟩
      (Returned G ⟨0x2de340#64, r, m⟩ ([(r 2 + 8#64, 16)] ++ (blockRanges x bs hs ++ os)) O.cost
        fun _ heap => ∃ os' P',
          (∀ s ∈ os', Fresh G m heap (blockRanges x bs hs ++ os) s) ∧ O.holds S heap b os' P' ∧
          P' B.header.hash = some (x, B) ∧
          ∀ K e, P' K = some e → K = B.header.hash ∨ P K = some e)

end BtcLean.Impl.ISA.RV64.Chain
