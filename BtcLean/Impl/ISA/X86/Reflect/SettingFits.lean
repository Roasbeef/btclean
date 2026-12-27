import BtcLean.Impl.ISA.X86.Reflect.Setting

/-!
  # The memories for which checked stretches on x86-64 are valid

  Checked claims:
  * Changes of writable bytes keep the conditions.
-/

namespace BtcLean.Impl.ISA.X86.Reflect.Setting

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open Wide (user)

/-- A memory for which the runs of this setting are valid. -/
structure Fits (G : Setting) (A : Assignment) (p : Permissions) (m : Memory) : Prop where
  /-- The mask of the table covers all lanes. -/
  ready : G.table.Ready
  /-- The memory ranges have their places and permissions. -/
  layout : Layout A (user p) G.shapes
  /-- The code is loaded. -/
  loaded : G.code.Loaded (user p) m

variable {G : Setting} {A : Assignment} {p : Permissions} {m heap : Memory}

/-- The setting still applies after changes of writable bytes. -/
theorem Fits.frozen (fits : G.Fits A p m) (same : Frozen (user p) m heap) : G.Fits A p heap :=
  ⟨fits.ready, fits.layout, loaded_frozen fits.loaded same⟩

end BtcLean.Impl.ISA.X86.Reflect.Setting
