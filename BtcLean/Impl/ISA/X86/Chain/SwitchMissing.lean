import BtcLean.Impl.ISA.X86.Chain.HoldCore
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The state behind a failed reorganizeChain on x86-64

  The function verifyReorganizationValidity has accepted all blocks of the other branch. But
  the coin cache can still miss a coin.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (CoinView Given IndexView)
open BtcLean.Impl.ISA.RV64.Chain
open Go

/-- The function returns an error behind `k` connected blocks, because the coin cache misses a
coin for the next one. Nothing is known about the coins. -/
structure SwitchMissing (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (J : RV64.Chain.VerifyPlace) (f' n : List (Word × Nat)) (s : BestStore) (f : Word)
      (W : Word → Word)
    (ys F : List BtcLean.Block) (depth k : Nat) (x : Word) (B : BtcLean.Block) (s' : BestStore)
    (e : Nat) (m : Memory) : Prop where
  /-- The function is running. -/
  state : HoldState G.base V S H f' n s' x (C.after ((ys.take k).reverse ++ F)).headers W depth e
    (holdRegs H.sp G.thread) m
  /-- The tip. -/
  tip : (f :: J.ws)[k]? = some x
  /-- The status bytes stay in their places. -/
  status : s'.status = s.status
  /-- The database has all nodes. -/
  clean : s'.dirty = ∅
  /-- The next block. -/
  block : ys[k]? = some B
  /-- The coin cache had all coins for the blocks before it. -/
  exist : ∀ (j : Nat) (B : BtcLean.Block), j < k → ys[j]? = some B →
    C.exist (C.after ((ys.take j).reverse ++ F)) B
  /-- It misses a coin for this one. -/
  missing : ¬C.exist (C.after ((ys.take k).reverse ++ F)) B

end BtcLean.Impl.ISA.X86.Chain
