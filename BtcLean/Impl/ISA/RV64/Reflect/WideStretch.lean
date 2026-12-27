import BtcLean.Impl.ISA.RV64.Reflect.Stretch
import BtcLean.Impl.ISA.RV64.Reflect.WideFits

/-!
  # Checked stretches of a function on the wide machine

  Checked claims:
  * A computation that succeeds proves that every state with the first
    description leads to a state with the last one.
  * Such stretches compose.
  * A conditional branch continues at the target that its condition selects.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect.Setting

open BtcLean.Impl.Btcd.RiscV (State Instruction)
open BtcLean.Impl.ISA.Reflect
open Wide (Frozen)

variable {G : Setting} {A : Assignment} {p : Permissions} {lib : Library} {s s' s'' : Snapshot}
  {u : State} {n : Nat}

/-- Every state with the first description leads to one with the second. -/
def WideLeads (G : Setting) (s s' : Snapshot) : Prop :=
  ∀ (A : Assignment) (p : Permissions) (lib : Library) (u : State), G.WideFits A p u.mem →
    s.Holds G.table A G.shapes u →
      Wide.Leads p lib u fun v => s'.Holds G.table A G.shapes v ∧ Frozen p u.mem v.mem

/-- Run a number of instructions and compare the result. -/
def wideCheck (G : Setting) (n : Nat) (s s' : Snapshot) : Bool :=
  match wideRun G.table G.shapes G.code n s with
  | .ok r => r.fits s'
  | _ => false

/-- A successful computation proves the stretch. -/
theorem wideLeads_of_check (h : G.wideCheck n s s' = true) : G.WideLeads s s' := by
  intro A p lib u fits held
  unfold wideCheck at h
  split at h
  · rename_i r eq
    exact (wideRun_holds fits.ready fits.layout fits.loaded held eq).mono
      fun v ⟨last, same⟩ => ⟨Snapshot.fits_holds h last, same⟩
  · contradiction

/-- Consecutive stretches compose. -/
theorem WideLeads.trans (one : G.WideLeads s s') (two : G.WideLeads s' s'') :
    G.WideLeads s s'' := by
  intro A p lib u fits held
  refine (one A p lib u fits held).bind fun v ⟨mid, same⟩ => ?_
  exact (two A p lib v (fits.frozen same) mid).mono fun w ⟨last, same'⟩ =>
    ⟨last, same.trans same'⟩

/-- A branch continues at the selected target. -/
theorem wide_branch {taken : Bool} {pc width : Nat} {op : Instruction}
    (loaded : G.code.Loaded p u.mem) (held : s.Holds G.table A G.shapes u) (at_ : s.pc = pc)
    (dec : G.code.fetch pc = some (op, width)) (even : pc % 2 = 0)
    (cond : condition u.regs op = some taken) :
    Wide.Leads p lib u fun v =>
      Snapshot.Holds G.table A G.shapes v ⟨G.target pc taken, s.regs, s.cells⟩ ∧ v.mem = u.mem :=
  .step (.inl (branch_step loaded held at_ dec even cond))
    (.done ⟨⟨rfl, held.regs, held.cells⟩, rfl⟩)

end BtcLean.Impl.ISA.RV64.Reflect.Setting
