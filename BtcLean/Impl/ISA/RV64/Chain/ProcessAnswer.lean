import BtcLean.Impl.ISA.RV64.Chain.BlocksAt
import BtcLean.Impl.ISA.RV64.Chain.BtcdLock
import BtcLean.Impl.ISA.RV64.Chain.ProcessOutcome

/-!
  # What btcd's ProcessBlock leaves behind

  The two results in X11 and X12 and the memory at the return.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Wide Go

/-- The function started in the memory `m` with the coins `c`, the headers `T` and the orphans
`P`. Its storage was in the ranges `old`. It returns with the registers `q` and the memory
`heap`. The lock is free. The function has made the objects `N`, which are inputs from now on. -/
structure ProcessAnswer (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView) (S : Given)
    (m : Memory) (old : List (Word × Nat)) (b i v x : Word) (times : Nat → Prop) (c : CoinState)
    (T : Hash256 → List BlockHeader) (P : Orphans) (B : BtcLean.Block)
    (behind : List BtcLean.Block → Prop) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The lock is free. -/
  free : LockAt heap (b + 124#64) 0#64 0#64 0#64
  /-- The new state and what the function has done. -/
  state : ∃ N s' t' c' W' f' T' ms' os' k' P', (∀ r ∈ N, Fresh G m heap [] r) ∧
    (∀ r ∈ ms' ++ os' ++ s'.ranges, Fresh G m heap old r) ∧ Extends S (S.keep heap N) ∧
    BlocksAt G V C (S.keep heap N) heap b i v s' t' c' W' f' T' ms' k' ∧
    O.holds (S.keep heap N) heap b os' P' ∧
    ProcessOutcome C times c T P x B behind (q 11) (q 12) c' T' P'

end BtcLean.Impl.ISA.RV64.Chain
