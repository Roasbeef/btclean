import BtcLean.Impl.ISA.BlockImages.BtcdAcceptRV64
import BtcLean.Impl.ISA.RV64.Chain.HeadersAt

/-!
  # The results of the second part of btcd's maybeAcceptBlockHeader

  The function saves the index. Then it decides if the header chain ends with the
  new block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go

/-- The header chain that ends with the block `H` gives way to the chain of the
header `h`. This header is the next one, or its chain has more work. -/
def Follows (T : Hash256 → List BlockHeader) (H : Hash256) (h : BlockHeader) : Prop :=
  h.prevBlockHash = H ∨ chainWork (T H) < chainWork (T h.hash)

/-- The function has saved the index, and the header chain ends with the right
block. Otherwise the database has failed, and nothing else has changed. After a
success, the nodes `left` are not saved. The
storage of the result is new, or it is a part of `old`. The map of
the index is that of `s₀`. -/
def Settled (G : Program) (V : IndexView) (P : HeaderChainParams) (S : Given) (m : Memory)
    (old : List (Word × Nat)) (i v : Word) (s₀ : HeaderStore) (dirty left : Finset Word)
    (T : Hash256 → List BlockHeader) (H : Hash256) (h : BlockHeader) (q : Nat → Word)
    (heap : Memory) : Prop :=
  ∃ s H', (∀ r ∈ s.ranges, Fresh G m heap old r) ∧ HeadersAt G V P S heap i v s T H' ∧
    s.node = s₀.node ∧ s.count = s₀.count ∧
    (q 10 = 0#64 ∧ q 11 ≠ 0#64 ∧ H' = H ∧ s.dirty = dirty ∧
        (∃ x ∈ dirty, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64) ∨
      q 11 = 0#64 ∧ q 12 = 0#64 ∧ s.dirty = left ∧
        (Follows T H h ∧ q 10 = 1#64 ∧ H' = h.hash ∨ ¬Follows T H h ∧ q 10 = 0#64 ∧ H' = H))

/-- A run of the second part of the function to its return. -/
abbrev Settles (G : Program) (V : IndexView) (P : HeaderChainParams) (S : Given) (m : Memory)
    (rs : List (Word × Nat)) (cost : Nat) (old : List (Word × Nat)) (u : Nat → Word) (i v : Word)
    (s₀ : HeaderStore) (dirty left : Finset Word) (T : Hash256 → List BlockHeader)
    (H : Hash256) (h : BlockHeader) (at_ : Word) (q : Nat → Word) (heap : Memory) : Prop :=
  Leads G.p G.lib ⟨at_, q, heap⟩ (Returned G ⟨btcdRV64AcceptHeaderBase, u, m⟩ rs cost
    (Settled G V P S m old i v s₀ dirty left T H h))

end BtcLean.Impl.ISA.RV64.Chain
