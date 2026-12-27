import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyPlus
import BtcLean.Impl.ISA.X86.Chain.HoldRun
import BtcLean.Impl.ISA.X86.Chain.VerifyPlace
import BtcLean.Impl.ISA.RV64.Chain.MoreLoaded
import BtcLean.Impl.ISA.RV64.Chain.StoreMoved
import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock
import BtcLean.Impl.ISA.RV64.Chain.SwitchFlags

/-!
  # The state behind a failed verifyReorganizationValidity on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView)
open BtcLean.Impl.ISA.RV64.Chain
open Go

/-- The function checkConnectBlock refuses the block `B` of the branch `ys`, and `k` blocks lie
between it and the fork. The status bytes of the branch say so. There is no view. -/
structure VerifyFailed (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (J : VerifyPlace) (f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (xs ys F : List BtcLean.Block) (depth k : Nat) (v : Word)
    (B : BtcLean.Block) (s' : BestStore) (c' : CoinState) (e : Nat) (q : Nat → Word)
    (m : Memory) : Prop where
  /-- The function is running. -/
  run : HoldRun G V C S H f n s' t l (refuse W J.ws k v) c' depth e q m
  /-- The loaded objects stay. -/
  more : MoreLoaded c c'
  /-- The status bytes stay in their places. -/
  moved : StoreMoved s s'
  /-- Few nodes have changed. -/
  few : s'.dirty.card ≤ s.dirty.card + J.ws.length
  /-- Few blocks and coins are loaded. -/
  count : c'.count ≤ c.count + switchCount xs + switchCount ys
  /-- There is no view any more. -/
  view : c'.view = none ∧ c'.inputs = none
  /-- The node. -/
  here : J.ws[k]? = some v
  /-- The block. -/
  block : ys[k]? = some B
  /-- The function checkConnectBlock accepts the blocks before it. -/
  passing : Passing C ys F k
  /-- It refuses this one. -/
  refused : ¬C.accepts (C.after ((ys.take k).reverse ++ F)) B

end BtcLean.Impl.ISA.X86.Chain
