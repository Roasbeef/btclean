import BtcLean.Impl.ISA.RV64.Chain.AttachRows
import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyPlus
import BtcLean.Impl.ISA.RV64.Chain.DetachRows
import BtcLean.Impl.ISA.X86.Chain.HoldRun
import BtcLean.Impl.ISA.X86.Chain.VerifyPlace
import BtcLean.Impl.ISA.RV64.Chain.MoreLoaded
import BtcLean.Impl.ISA.RV64.Chain.StoreMoved
import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock
import BtcLean.Impl.ISA.RV64.Chain.SwitchFlags

/-!
  # The state behind a successful verifyReorganizationValidity on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView)
open BtcLean.Impl.ISA.RV64.Chain
open Go

/-- verifyReorganizationValidity has loaded the blocks `xs` of the best chain and checked the
blocks `ys` of the other branch. Both come behind the blocks `F`. The nodes of the branch have
the bit for valid blocks. The arrays show the loaded blocks and the spent coins. -/
structure VerifyPassed (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (J : VerifyPlace) (f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (xs ys F : List BtcLean.Block) (depth : Nat)
    (s' : BestStore) (c' : CoinState) (e : Nat) (q : Nat → Word) (m : Memory) : Prop where
  /-- The function is running. -/
  run : HoldRun G V C S H f n s' t l (raise W J.ws 2#64) c' depth e q m
  /-- The loaded objects stay. -/
  more : MoreLoaded c c'
  /-- The status bytes stay in their places. -/
  moved : StoreMoved s s'
  /-- Few nodes have changed. -/
  few : s'.dirty.card ≤ s.dirty.card + J.ws.length
  /-- Few blocks and coins are loaded. -/
  count : c'.count ≤ c.count + switchCount xs + switchCount ys
  /-- The function checkConnectBlock accepts all blocks of the branch. -/
  passing : Passing C ys F J.ws.length
  /-- The blocks to detach. -/
  old : DetachRows J.toVerifyPlace xs F c' m J.vs.length
  /-- The blocks to attach. -/
  new : AttachRows J.toVerifyPlace ys F c' m J.ws.length

end BtcLean.Impl.ISA.X86.Chain
