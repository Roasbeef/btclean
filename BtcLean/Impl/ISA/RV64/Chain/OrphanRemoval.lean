import BtcLean.Impl.ISA.RV64.Chain.OrphanLibrary

/-!
  # The function of btcd that takes a block out of the orphan pool

  The function `removeOrphanBlock` deletes the block from both maps of the pool. The field of this
  structure is the theorem that a proof of its machine code would give.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function that removes an orphan from the pool of the BlockChain at `b`. -/
structure OrphanRemoval (G : Program) (O : OrphanView) (b : Word) : Prop where
  /-- `removeOrphanBlock` takes the orphan at X11 out of the pool. The structure has the address
  of the block with the hash `K` first. -/
  remove : ∀ (S : Given) (r : Nat → Word) (m : Memory) (os hs : List (Word × Nat)) (P : Orphans)
      (K : Hash256) (o x : Word) (B : BtcLean.Block) (n : Nat),
    Ready G S r m [(r 2 + 8#64, 16)] os O.deep O.cost → (∀ s ∈ os, Able G S s) →
    Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16) → r 10 = b → r 11 = o →
    Shown G.p.readable 8 (o, 8) → readLE m o 8 = x → BlockCells G S m hs x B n →
    O.holds S m b os P → P K = some (x, B) → Linked G.p O.code m →
    Leads G.p G.lib ⟨0x2de100#64, r, m⟩
      (Returned G ⟨0x2de100#64, r, m⟩ ([(r 2 + 8#64, 16)] ++ os) O.cost fun _ heap => ∃ os',
        (∀ s ∈ os', Fresh G m heap os s) ∧ O.holds S heap b os' (Function.update P K none) ∧
          readLE heap o 8 = x)

end BtcLean.Impl.ISA.RV64.Chain
