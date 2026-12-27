import BtcLean.Impl.ISA.BlockRules.CoinLocks
import BtcLean.Impl.ISA.RV64.Chain.BtcdSequenceStep
import BtcLean.Impl.ISA.X86.Chain.BtcdMedianTime
import BtcLean.Impl.ISA.X86.Chain.BtcdSequenceNode
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.X86.Chain.Go.Commit
import BtcLean.Impl.ISA.X86.Chain.LockBits
import BtcLean.Impl.ISA.X86.Chain.SequenceCode

/-!
  # The state of btcd's calcSequenceLock on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Given Now Pool)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `calcSequenceLock` writes besides the maps. The lock is at `a`. -/
abbrev lockWrites (x a : Word) : List (Word × Nat) :=
  [(a, 16), (x + 18446744073709551384#64, 232), (x + 8#64, 40)]

/-- What it relies on. The view is at `v`. -/
abbrev lockHolds (x v a : Word) : List (Word × Nat) :=
  [(a, 16), (x + 18446744073709551384#64, 232), (x + 8#64, 40), (x, 8), (v, 8)]

/-- The state of `calcSequenceLock`. -/
structure LockState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v a : Word)
    (depth k : Nat) (p : Word) (bs : List Word) (txs : List Tx) (hs ks : List (Word × Nat))
    (t : CoinTable) (n : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : SequenceCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551384#64) depth (lockWrites x a) (lockHolds x v a)
    [(a, 16)] k heap
  /-- The function owns the coins and other ranges. -/
  pool : Pool G.base S A (x + 18446744073709551384#64) (lockHolds x v a) (hs ++ ks) heap
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n

end BtcLean.Impl.ISA.X86.Chain
