import BtcLean.Impl.ISA.X86.LoopTurnCode

/-!
  # What the end of a script needs on x86-64

  Checked claims:
  * This module contains only a definition.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Loop

/-- What the end of a script needs, whatever the list of scripts is. The runtime calls get `d`
bytes of the stack. -/
structure EndNeeds (j : Job) (lib : Library) (d : Nat) : Prop extends TurnCode j lib d where
  /-- The version of the engine is zero. -/
  version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0
  /-- The script runs under the legacy rules. -/
  base : j.ctx.sigVersion = .base ∧ j.pl.tap = 0
  /-- The main stack still has its first array. -/
  rows : j.pl.rows = 1003

end BtcLean.Impl.ISA.X86.Loop
