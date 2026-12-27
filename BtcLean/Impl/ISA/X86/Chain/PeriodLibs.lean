import BtcLean.Impl.ISA.BlockImages.BtcdViewAMD64
import BtcLean.Impl.ISA.RV64.Chain.PeriodBlock
import BtcLean.Impl.ISA.RV64.Chain.PeriodCall
import BtcLean.Impl.ISA.RV64.Chain.PeriodSite
import BtcLean.Impl.ISA.X86.Chain.Go.Logger
import BtcLean.Impl.ISA.X86.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.StateLibrary
import BtcLean.Impl.ISA.X86.Chain.LogTypes
import BtcLean.Impl.ISA.X86.Chain.VoteLibs

/-!
  # The libraries for btcd's loop over the periods on x86-64

  `thresholdState` goes back over the periods of a chain and then computes the state of a soft
  fork for each of them. The places of a run are the same as on RV64.

  Checked claims: none. This module lists what the loop relies on.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Constant Given IndexView StateView back)
open BtcLean.Impl.ISA.RV64.Chain (PeriodSite)
open BtcLean.Consensus BlockRules Go

/-- What the functions of the loop rely on. -/
structure PeriodLibs (G : Program) (S : Given) (V : IndexView) (W : StateView) (t o j : Word) :
    Prop where
  /-- The libraries of the soft fork code. -/
  libs : VoteLibs G S V
  /-- The types of the arguments of a log line. -/
  logs : LogTypes S
  /-- The method `Debugf`. -/
  logger : Logger G S 0xfb1620#64 t o j
  /-- The runtime moves a slice to a new array. -/
  msg : MessageLibrary G
  /-- The type of a pointer to a node. -/
  pointer : Constant S btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType
  /-- The map with the known states. -/
  states : StateLibrary G W

/-- The places of the call. The loops start at the last block of the last full period. The node
of the last block of the chain is in RBX. -/
def periodSite (S : Given) (T : Hash256 → List BlockHeader) (f : List (BitVec 8) → Word) (n : Nat)
    (F : SoftFork) (d b i p : Word) (period threshold : Nat) (l : List BlockHeader)
    (old : List (Word × Nat)) (cost : Nat) (r : Nat → Word) : PeriodSite where
  b := b
  i := i
  d := d
  p := p
  F := F
  period := period
  threshold := threshold
  T := T
  f := f
  n := n
  a := back S (r 3) (l.length % period)
  chain := l.drop (l.length % period)
  count := l.length / period
  cost := cost
  old := old

end BtcLean.Impl.ISA.X86.Chain
