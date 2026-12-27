import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock
import BtcLean.Impl.ISA.X86.Chain.HoldRun

/-!
  # The state behind a successful reorganizeChain on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView)
open BtcLean.Impl.ISA.RV64.Chain
open Go

/-- The best chain has the blocks `ys` on top of the blocks `F`, and the last of the nodes `ws`
is the tip. The coin cache had all coins for these blocks. The number of loaded blocks and coins
is at most `T`. -/
structure SwitchDone (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (ws : List Word) (f n : List (Word × Nat)) (s : BestStore) (W : Word → Word) (c : CoinState)
    (ys F : List BtcLean.Block) (depth T : Nat) (x : Word) (s' : BestStore) (c' : CoinState)
    (e : Nat) (q : Nat → Word) (m : Memory) : Prop where
  /-- The function is running. -/
  run : HoldRun G V C S H f n s' x (C.after (ys.reverse ++ F)).headers W c' depth e q m
  /-- The tip. -/
  tip : ws.getLast? = some x
  /-- The best chain. -/
  chain : c'.chain = ys.reverse ++ F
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
  count : c'.count ≤ T
  /-- The coin cache had all coins. -/
  exist : ∀ (j : Nat) (B : BtcLean.Block), ys[j]? = some B →
    C.exist (C.after ((ys.take j).reverse ++ F)) B

end BtcLean.Impl.ISA.X86.Chain
