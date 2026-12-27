import BtcLean.Impl.ISA.RV64.Chain.GivenMore
import BtcLean.Impl.ISA.RV64.Chain.Orphan
import BtcLean.Impl.ISA.RV64.Chain.SaveLibrary

/-!
  # A waiting block that btcd can accept

  A block stays in the orphan pool while the node accepts other blocks. This module has what
  maybeAcceptBlock needs of it.

  Checked claims:
  * `OrphanReady.more`: the block stays ready if other blocks join the database, if there are
    more inputs, and if the memory only changes outside the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The block of `o` waits in the pool of the BlockChain at `b`. The database has the blocks
`stored`, and it does not have this one. -/
structure OrphanReady (G : Program) (C : CoinView) (S : Given) (m : Memory) (b : Word)
    (stored : Hash256 → Option BtcLean.Block) (o : Orphan) : Prop where
  /-- It is a block that btcd has not stored. -/
  block : NewBlock G C S stored o.x o.txs o.block
  /-- The functions for the coins can use it. -/
  lends : ∀ S', Extends S S' → Lends G C S' b o.x o.block
  /-- The caches of its transactions. -/
  caches : List.Forall₂ (Caches G m o.hashes) o.txs o.block.txs.val
  /-- Its other fields. The height can be any number. -/
  fields : ∃ j, BlockCells G S m o.hashes o.x o.block j
  /-- The hash of the block has been computed. -/
  cached : readLE m (o.x + 56#64) 8 ≠ 0#64
  /-- No function changes it. -/
  hash : Text G S (readLE m (o.x + 56#64) 8) o.block.header.hash.bytes
  /-- The first byte of the message can be read. -/
  shown : Shown G.p.readable 1 (S.data o.x, 1)
  /-- The block is not on the stack. -/
  off : ∀ r ∈ o.field :: o.cells, Off G r
  /-- The structures btcutil.Tx do not meet. -/
  pairs : (boxCells o.txs).Pairwise Apart
  /-- They do not meet the hashes. -/
  away : ∀ r ∈ boxCells o.txs, Away r o.hashes

variable {G : Program} {C : CoinView} {S S' : Given} {m heap : Memory} {b : Word}
  {stored stored' : Hash256 → Option BtcLean.Block} {o : Orphan}

/-- Other blocks, more inputs and writes outside the block keep it ready. -/
theorem OrphanReady.more (h : OrphanReady G C S m b stored o) (e : Extends S S')
    (new : stored' o.block.header.hash = none) (field : Same o.field m heap)
    (cells : ∀ r ∈ o.cells, Same r m heap) : OrphanReady G C S' heap b stored' o := by
  have pointer : readLE heap (o.x + 56#64) 8 = readLE m (o.x + 56#64) 8 :=
    field.read (by region)
  have data : S'.data o.x = S.data o.x := e.data h.block.box.own
  refine
    { block := { h.block.more e with fresh := new }
      lends := fun S'' e' => h.lends S'' (e.trans e')
      caches := caches_same h.caches (fun r mem => cells r (List.mem_append_left _ mem))
        (List.Subset.refl _) fun r mem => cells r (List.mem_append_right _ mem)
      fields := ?_
      cached := pointer.symm ▸ h.cached
      hash := pointer.symm ▸ e.text h.hash
      shown := data.symm ▸ h.shown
      off := h.off
      pairs := h.pairs
      away := h.away }
  obtain ⟨j, fields⟩ := h.fields
  refine ⟨j, (fields.lift e).same (fun x hit => field x
    ((show Part (o.x + 8#64, 56) o.field by region) x hit)) ?_ (List.Subset.refl _)
    fun r mem => cells r (List.mem_append_right _ mem)⟩
  exact (field.read (by region)).trans fields.height

end BtcLean.Impl.ISA.RV64.Chain
