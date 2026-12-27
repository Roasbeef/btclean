import BtcLean.Impl.ISA.RV64.Chain.Go.BulkBarrier
import BtcLean.Impl.ISA.RV64.Chain.Go.Logger
import BtcLean.Impl.ISA.RV64.Chain.LogTypes
import BtcLean.Impl.ISA.RV64.Chain.VoteLibs

/-!
  # What a change of btcd's soft fork state needs

  The function `thresholdStateTransition` asks for the times of the vote and writes one line
  to the log. It uses the methods `Debugf` and `Tracef` of the logger.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- The libraries and the constants for a change of the state. The logger has its methods at
`t` and its object at `o`. The method `Debugf` starts at `f` and `Tracef` at `f'`. -/
structure StepLibs (G : Program) (S : Given) (V : IndexView) (t o f f' : Word) : Prop where
  /-- The libraries for the times. -/
  libs : VoteLibs G S V
  /-- The write barrier for a whole object. -/
  bulk : BulkBarrier G
  /-- The types of the arguments of a log line. -/
  logs : LogTypes S
  /-- The method `Debugf`. -/
  debug : Logger G S 0xa77560#64 t o f
  /-- The method `Tracef`. -/
  trace : LogMethod G S 0xa77560#64 112#64 t o f'

end BtcLean.Impl.ISA.RV64.Chain
