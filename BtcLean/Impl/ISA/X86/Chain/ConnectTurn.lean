import BtcLean.Impl.ISA.RV64.Chain.AttachRows
import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock
import BtcLean.Impl.ISA.X86.Chain.HoldRun
import BtcLean.Impl.ISA.X86.Chain.SwitchSlots

/-!
  # The state between two blocks to connect on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView)
open BtcLean.Impl.ISA.RV64.Chain
open Go

/-- reorganizeChain has connected the first `k` blocks of `ys` behind the blocks `F`. The node
at the fork is `f`, and the tip is now `x`. The coin cache had all coins for these blocks. -/
structure ConnectTurn (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (J : RV64.Chain.VerifyPlace) (n : List (Word × Nat)) (s : BestStore) (back' base p t f : Word)
    (W : Word → Word) (c : CoinState) (ys F : List BtcLean.Block) (depth k : Nat) (x : Word)
    (s' : BestStore) (c' : CoinState) (e : Nat) (q : Nat → Word) (m : Memory) : Prop where
  /-- The function is running. -/
  run : HoldRun G V C S H (switchFrame H.sp J) n s' x
    (C.after ((ys.take k).reverse ++ F)).headers W c' depth e q m
  /-- The tip. -/
  tip : (f :: J.ws)[k]? = some x
  /-- The best chain. -/
  chain : c'.chain = (ys.take k).reverse ++ F
  /-- The database. -/
  stored : c'.stored = c.stored
  /-- The loaded blocks stay. -/
  blocks : ∀ x B n, c.blocks x B n → c'.blocks x B n
  /-- The coin cache fits to the best chain. -/
  settled : c'.ahead = none
  /-- The status bytes stay in their places. -/
  status : s'.status = s.status
  /-- The database has all nodes. -/
  clean : s'.dirty = ∅
  /-- Few blocks and coins are loaded. -/
  count : c'.count ≤ c.count + switchCount (ys.take k)
  /-- The coin cache had all coins. -/
  exist : ∀ (j : Nat) (B : BtcLean.Block), j < k → ys[j]? = some B →
    C.exist (C.after ((ys.take j).reverse ++ F)) B
  /-- The blocks to attach. -/
  new : AttachRows J ys F c' m J.ws.length
  /-- The variables of the function. -/
  slots : SwitchSlots H.sp back' base H.b p t J m
  /-- The node at the fork. -/
  fork : readLE m (H.sp + 160#64) 8 = f

end BtcLean.Impl.ISA.X86.Chain
