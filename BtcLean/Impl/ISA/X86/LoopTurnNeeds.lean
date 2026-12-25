import BtcLean.Impl.ISA.LoopSpared
import BtcLean.Impl.ISA.LoopSteady
import BtcLean.Impl.ISA.X86.LoopTurnCode

/-!
  # What the change between two scripts needs on x86-64

  Checked claims:
  * The structure `TurnNeeds` lists the code, the runtime calls and the facts on
    the list of scripts that the proofs of the change use.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Loop

/-- What the end of a script needs besides the state of the loop. The runtime
calls get `d` bytes of the stack. -/
structure TurnNeeds (j : Job) (lib : Library) (d : Nat) (S : Scripts) : Prop
    extends TurnCode j lib d where
  /-- The number of scripts is small. -/
  few : j.pl.count < 2 ^ 61
  /-- The version of the engine is zero. -/
  version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0
  /-- The scripts of the list. -/
  entry : ∀ I m, j.extra I m → ∀ i < j.pl.count,
    ScriptAt j.p I m j.pl.table i (S i).2.1 (S i).2.2 (S i).1
  /-- btcd has parsed them. -/
  parsed : ∀ i < j.pl.count, Spend.Parses (S i).1
  /-- They run under the legacy rules. -/
  base : j.ctx.sigVersion = .base ∧ j.pl.tap = 0

end BtcLean.Impl.ISA.X86.Loop
