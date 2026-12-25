import BtcLean.Impl.ISA.RV64.LoopEndNeeds

/-!
  # What the change of the script in btcd's loop on RV64 needs

  If other scripts of the list follow, then all of them run under the legacy rules.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.Loop

/-- What the end of a script needs if it runs under the legacy rules. -/
structure TurnNeeds (j : Job) (lib : Library) (S : Scripts) : Prop extends EndNeeds j lib S where
  /-- The scripts run under the legacy rules. -/
  base : j.ctx.sigVersion = .base ∧ j.pl.tap = 0

end BtcLean.Impl.ISA.RV64.Loop
