import BtcLean.Impl.ISA.X86.Chain.AttachCells
import BtcLean.Impl.ISA.X86.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.X86.Chain.HoldRun
import BtcLean.Impl.ISA.RV64.Chain.MoreLoaded
import BtcLean.Impl.ISA.RV64.Chain.StoreMoved
import BtcLean.Impl.ISA.RV64.Chain.SwitchFlags
import BtcLean.Impl.ISA.X86.Chain.VerifySlots

/-!
  # The state behind a failed check on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView cursor)
open BtcLean.Impl.ISA.RV64.Chain
open Go

/-- verifyReorganizationValidity has checked the first `k` blocks of `xs`. The check of the
next one, with the node `v`, has failed. -/
structure AttachStop (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (J : VerifyPlace) (n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (p : Word) (xs : List BtcLean.Block) (depth k : Nat)
    (v x w : Word) (s' : BestStore) (c' : CoinState) (e : Nat) (q : Nat → Word)
      (m : Memory) :
    Prop where
  /-- The function is running. -/
  run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s' t l (raise W (J.ws.take k) 2#64) c'
    depth e q m
  /-- The loaded objects stay. -/
  more : MoreLoaded c c'
  /-- The status bytes stay in their places. -/
  moved : StoreMoved s s'
  /-- Few nodes have changed. -/
  few : s'.dirty.card ≤ s.dirty.card + k
  /-- Few blocks and coins are loaded. -/
  count : c'.count ≤ c.count + switchCount (xs.take (k + 1))
  /-- There is no view any more. -/
  view : c'.view = none ∧ c'.inputs = none
  /-- The variables of the function. -/
  slots : VerifySlots H.sp H.b p J m
  /-- Those of the loop. -/
  cells : AttachCells H.sp (cursor J.ls k) v x w m
  /-- The error. -/
  error : q 0 = ruleErrorTable

end BtcLean.Impl.ISA.X86.Chain
