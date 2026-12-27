import BtcLean.Impl.ISA.RV64.Reflect.Setting

/-!
  # The states for which checked stretches are valid

  Checked claims:
  * The record names what the memory, the permissions and the library must
    have.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect.Setting

open BtcLean.Impl.Btcd.RiscV (State)
open BtcLean.Impl.ISA.Reflect

/-- A state for which the runs of this setting are valid. -/
structure Fits (G : Setting) (A : Assignment) (p : Permissions) (lib : Library)
    (u : State) : Prop where
  /-- The mask of the table covers all lanes. -/
  ready : G.table.Ready
  /-- The memory ranges have their places and permissions. -/
  layout : Layout A p G.shapes
  /-- The code is loaded. -/
  loaded : G.code.Loaded p u.mem
  /-- The library function is available. -/
  reverses : Reverses p lib G.entry

end BtcLean.Impl.ISA.RV64.Reflect.Setting
