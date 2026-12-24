import BtcLean.Impl.ISA.Served
import BtcLean.Impl.ISA.RV64.Block

/-!
  # RV64 runs that call modeled library services

  The checked steps of a run are the permission-checked instructions of
  the RV64 machine.

  Checked claims:
  * A checked block leads to the rest of the run.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (State)

/-- The contract for calls that leave the checked RV64 code. -/
abbrev Library := ISA.Library State

/-- Checked RV64 code and modeled calls lead to the conclusion. -/
abbrev Served (p : Permissions) := ISA.Served (CheckedStep p)

variable {p : Permissions} {lib : Library} {post out : State → Prop} {s : State}

/-- A checked block leads to the rest of the run. -/
theorem Served.block (h : CheckedArrives p s post) (k : ∀ t, post t → Served p lib out t) :
    Served p lib out s := by
  obtain ⟨t, path, hp⟩ := h
  exact .code path (k t hp)

end BtcLean.Impl.ISA.RV64
