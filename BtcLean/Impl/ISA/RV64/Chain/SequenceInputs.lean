import BtcLean.Impl.ISA.BlockImages.BtcdConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdGlobals
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.CoinInputs

/-!
  # The constants for the relative lock times in btcd on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The constants for the relative lock times. -/
structure SequenceInputs (G : Program) (S : Given) : Prop where
  /-- The constants for the coins. -/
  coins : CoinInputs G S
  /-- The method table of a node. -/
  tables : BtcdTables G S
  /-- The global variables. -/
  globals : BtcdGlobals G S
  /-- The type `SequenceLock`. -/
  lock : Constant S btcdRV64SequenceLockTypeBase btcdRV64SequenceLockType
  /-- The number that changes a time of the package `time` into seconds since 1970, minus one. -/
  limit : Constant S btcdRV64SequenceLimitBase btcdRV64SequenceLimit
  /-- It can be read. -/
  limitShown : Shown G.p.readable 8 (btcdRV64SequenceLimitBase, 8)

end BtcLean.Impl.ISA.RV64.Chain
