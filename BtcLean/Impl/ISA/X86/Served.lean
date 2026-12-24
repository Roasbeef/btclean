import BtcLean.Impl.ISA.Served
import BtcLean.Impl.ISA.X86.CheckedBlock

/-!
  # x86-64 runs that call modeled library services

  The checked steps of a run are the permission-checked instructions of
  the x86-64 machine.

  Checked claims:
  * A checked block leads to the rest of the run.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The contract for calls that leave the checked x86-64 code. -/
abbrev Library := ISA.Library State

/-- Checked x86-64 code and modeled calls lead to the conclusion. -/
abbrev Served (p : Permissions) := ISA.Served (CheckedStep p)

variable {p : Permissions} {lib : Library} {post out : State → Prop} {s : State}

/-- A checked block leads to the rest of the run. -/
theorem Served.block (h : CheckedArrives p s post) (k : ∀ t, post t → Served p lib out t) :
    Served p lib out s := by
  obtain ⟨_, t, path, hp⟩ := h
  exact .code path (k t hp)

end BtcLean.Impl.ISA.X86
