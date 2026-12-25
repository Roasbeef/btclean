import BtcLean.Impl.ISA.X86.ExecuteDispatchTls
import BtcLean.Impl.ISA.X86.Served

/-!
  # The segment base of a served run on x86-64

  Go keeps the address of its thread data in the FS segment base. No modeled
  instruction writes this register. So a run keeps it if the library does.

  Checked claims:
  * Every conclusion of a run also holds together with the first segment base.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.RV64 (Permissions)

/-- No call of the library changes the segment base. -/
def Steady (lib : Library) : Prop := ∀ s t, lib.ready s → lib.reply s t → t.fsBase = s.fsBase

variable {p : Permissions} {lib : Library} {post : State → Prop} {s : State}

/-- A run also keeps the segment base. -/
theorem Served.fsBase (h : Served p lib post s) (steady : Steady lib) :
    Served p lib (fun t => post t ∧ t.fsBase = s.fsBase) s :=
  h (fun s => Served p lib (fun t => post t ∧ t.fsBase = s.fsBase) s)
    (fun _ done => .done ⟨done, rfl⟩)
    (fun _ _ path rest => .code path (rest.mono fun _ k =>
      ⟨k.1, k.2.trans (CheckedTrace.fsBase path)⟩))
    fun s ready some rest => .call ready some fun t reply =>
      (rest t reply).mono fun _ k => ⟨k.1, k.2.trans (steady s t ready reply)⟩

end BtcLean.Impl.ISA.X86
