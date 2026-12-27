import BtcLean.Impl.ISA.BlockImages.BtcdAcceptAMD64
import BtcLean.Impl.ISA.RV64.Chain.AcceptSettled
import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # The results of the second part of btcd's maybeAcceptBlockHeader on x86-64

  The function saves the index. Then it decides if the header chain ends with the
  new block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (Follows HeaderStore HeadersAt)
open BtcLean.Impl.ISA.RV64.Go (Fresh Given IndexView)
open BtcLean.Consensus
open Wide Go

/-- The function has saved the index, and the header chain ends with the right
block. Otherwise the database has failed, and nothing else has changed. The
storage of the result is new, or it is a part of `old`. The map of
the index is that of `s₀`. -/
def HeaderSettled (G : Program) (V : IndexView) (P : HeaderChainParams) (S : Given) (m : Memory)
    (old : List (Word × Nat)) (i v : Word) (s₀ : HeaderStore) (dirty : Finset Word)
    (T : Hash256 → List BlockHeader) (H : Hash256) (h : BlockHeader) (q : Nat → Word)
    (heap : Memory) : Prop :=
  ∃ s H', (∀ r ∈ s.ranges, Fresh G.base m heap old r) ∧ HeadersAt G.base V P S heap i v s T H' ∧
    s.node = s₀.node ∧ s.count = s₀.count ∧
    (q 0 = 0#64 ∧ q 3 ≠ 0#64 ∧ H' = H ∧ s.dirty = dirty ∧
        (∃ x ∈ dirty, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64) ∨
      q 3 = 0#64 ∧ q 1 = 0#64 ∧ s.dirty = ∅ ∧
        (Follows T H h ∧ q 0 = 1#64 ∧ H' = h.hash ∨ ¬Follows T H h ∧ q 0 = 0#64 ∧ H' = H))

/-- A run of the second part of the function to its return. The function has
started with the registers `u`, the flags `f` and the memory `m`. -/
abbrev Settles (G : Program) (V : IndexView) (P : HeaderChainParams) (S : Given)
    (rs : List (Word × Nat)) (cost : Nat) (m : Memory) (old : List (Word × Nat)) (u : Nat → Word)
    (f : Flags) (fs i v : Word) (s₀ : HeaderStore) (dirty : Finset Word)
    (T : Hash256 → List BlockHeader) (H : Hash256) (h : BlockHeader) (at_ : Word) (q : Nat → Word)
    (g : Flags) (heap : Memory) : Prop :=
  Leads G.p G.lib ⟨at_, q, g, heap, fs⟩ (Returned G ⟨btcdAMD64AcceptHeaderBase, u, f, m, fs⟩ rs cost
    (HeaderSettled G V P S m old i v s₀ dirty T H h))

end BtcLean.Impl.ISA.X86.Chain
