import BtcLean.Impl.ISA.RV64.Chain.AttachRows
import BtcLean.Impl.ISA.RV64.Chain.DetachRows
import BtcLean.Impl.ISA.X86.Chain.DetachSlots
import BtcLean.Impl.ISA.X86.Chain.HoldRun
import BtcLean.Impl.ISA.RV64.Chain.MoreLoaded
import BtcLean.Impl.ISA.RV64.Chain.StoreMoved
import BtcLean.Impl.ISA.RV64.Chain.SwitchFlags
import BtcLean.Impl.ISA.X86.Chain.VerifySlots

/-!
  # The state between two blocks to attach on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView)
open BtcLean.Impl.ISA.RV64.Chain
open Go

/-- verifyReorganizationValidity has checked the first `k` blocks of `xs`, which come behind
the blocks `F`. Their nodes have the bit for valid blocks. The view shows the coins behind
these blocks. The first loop has loaded the blocks `ds`. -/
structure AttachTurn (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (J : VerifyPlace) (n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (p : Word) (ds xs F : List BtcLean.Block) (depth k : Nat)
    (s' : BestStore) (c' : CoinState) (e : Nat) (q : Nat → Word) (m : Memory) : Prop where
  /-- The function is running. -/
  run : HoldRun G V C S H (verifyFrame H.sp J) n s' t l (raise W (J.ws.take k) 2#64) c' depth e q m
  /-- The loaded objects stay. -/
  more : MoreLoaded c c'
  /-- The status bytes stay in their places. -/
  moved : StoreMoved s s'
  /-- Few nodes have changed. -/
  few : s'.dirty.card ≤ s.dirty.card + k
  /-- Few blocks and coins are loaded. -/
  count : c'.count ≤ c.count + switchCount (xs.take k)
  /-- The view. -/
  view : c'.view = some (p, (xs.take k).reverse ++ F)
  /-- The variables of the function. -/
  slots : VerifySlots H.sp H.b p J m
  /-- The slices of the first loop. -/
  loop : DetachSlots H.sp J J.vs.length m
  /-- Their elements. -/
  old : DetachRows J.toVerifyPlace ds F c' m J.vs.length
  /-- The blocks to attach. -/
  new : AttachRows J.toVerifyPlace xs F c' m k

end BtcLean.Impl.ISA.X86.Chain
