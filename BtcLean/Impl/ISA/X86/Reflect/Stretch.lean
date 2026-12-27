import BtcLean.Impl.ISA.X86.Reflect.SettingFits

/-!
  # Checked stretches of an x86-64 function

  Checked claims:
  * A computation that succeeds proves that every state with the first
    description leads to a state with the last one.
  * Such stretches compose.
-/

namespace BtcLean.Impl.ISA.X86.Reflect.Setting

open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open Wide (user)

variable {G : Setting} {s s' s'' : Snapshot} {n : Nat}

/-- Every state with the first description leads to one with the second. -/
def Leads (G : Setting) (s s' : Snapshot) : Prop :=
  ∀ (A : Assignment) (p : Permissions) (lib : Library) (u : State), G.Fits A p u.mem →
    s.Holds G.table A G.shapes u →
      Wide.Leads p lib u fun v =>
        s'.Holds G.table A G.shapes v ∧ Frozen (user p) u.mem v.mem

/-- A successful computation proves the stretch. -/
theorem leads_of_check (h : G.check n s s' = true) : G.Leads s s' := by
  intro A p lib u fits held
  unfold check at h
  split at h
  · rename_i r eq
    exact (run_holds fits.ready fits.layout fits.loaded held eq).mono
      fun v ⟨last, same⟩ => ⟨Snapshot.fits_holds h last, same⟩
  · contradiction

/-- Consecutive stretches compose. -/
theorem Leads.trans (one : G.Leads s s') (two : G.Leads s' s'') : G.Leads s s'' := by
  intro A p lib u fits held
  refine (one A p lib u fits held).bind fun v ⟨mid, same⟩ => ?_
  exact (two A p lib v (fits.frozen same) mid).mono fun w ⟨last, same'⟩ =>
    ⟨last, same.trans same'⟩

end BtcLean.Impl.ISA.X86.Reflect.Setting
