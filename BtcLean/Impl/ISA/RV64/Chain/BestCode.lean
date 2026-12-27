import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdLockRV64
import BtcLean.Impl.ISA.BlockImages.BtcdViewRV64
import BtcLean.Impl.ISA.RV64.Chain.ConnectParts
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinView
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.SwitchParts
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts

/-!
  # The code for btcd's connectBestChain

  Checked claims:
  * `BestCode.frozen`: a run does not change the code.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The functions for the best chain are loaded. -/
structure BestCode (G : Program) (C : CoinView) (m : Memory) : Prop where
  /-- The part of connectBestChain that all paths use. -/
  best : Linked G.p BtcdBestRV64.image m
  /-- The jumps between distant functions. -/
  jumps : Linked G.p BtcdJumpsRV64.image m
  /-- The functions for a lock. -/
  locks : Linked G.p BtcdLockRV64.image m
  /-- The functions for the block index. -/
  index : Linked G.p BtcdIndexRV64.image m
  /-- The functions for the view of the best chain. -/
  views : Linked G.p BtcdViewRV64.image m
  /-- The function connectBestChain. -/
  connect : Linked G.p ConnectPart.image m
  /-- The function reorganizeChain. -/
  switch : Linked G.p SwitchPart.image m
  /-- The function verifyReorganizationValidity. -/
  verify : Linked G.p VerifyPart.image m
  /-- The functions for the coins. -/
  coins : Linked G.p C.code m

variable {G : Program} {C : CoinView} {m heap : Memory}

/-- A run does not change the code. -/
theorem BestCode.frozen (h : BestCode G C m) (same : Frozen G.p m heap) : BestCode G C heap :=
  ⟨h.best.frozen same, h.jumps.frozen same, h.locks.frozen same, h.index.frozen same,
    h.views.frozen same, h.connect.frozen same, h.switch.frozen same, h.verify.frozen same,
    h.coins.frozen same⟩

end BtcLean.Impl.ISA.RV64.Chain
