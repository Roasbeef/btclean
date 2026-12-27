import BtcLean.Impl.ISA.RV64.Reflect.Setting
import BtcLean.Impl.ISA.RV64.Reflect.WideRun

/-!
  # The memories for which checked stretches on the wide machine are valid

  Checked claims:
  * Changes of writable bytes keep the conditions.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect.Setting

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Reflect
open Wide (Frozen)

/-- A memory for which the runs of this setting are valid. -/
structure WideFits (G : Setting) (A : Assignment) (p : Permissions) (m : Memory) : Prop where
  /-- The mask of the table covers all lanes. -/
  ready : G.table.Ready
  /-- The memory ranges have their places and permissions. -/
  layout : Layout A p G.shapes
  /-- The code is loaded. -/
  loaded : G.code.Loaded p m

variable {G : Setting} {A : Assignment} {p : Permissions} {m heap : Memory}

/-- The setting still applies after changes of writable bytes. -/
theorem WideFits.frozen (fits : G.WideFits A p m) (same : Frozen p m heap) :
    G.WideFits A p heap :=
  ⟨fits.ready, fits.layout, fits.loaded.frozen same⟩

end BtcLean.Impl.ISA.RV64.Reflect.Setting
