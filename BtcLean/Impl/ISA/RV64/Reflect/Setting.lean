import BtcLean.Impl.ISA.RV64.Reflect.Run

/-!
  # Checked stretches of a function

  A function runs in stretches. The kernel checks each one by computation.
  The generator of the descriptions does not have to be trusted.

  Checked claims:
  * A computation that succeeds proves that every state with the first
    description leads to a state with the last one.
  * Such stretches compose.
  * A conditional branch continues at the target that its condition selects.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect

open BtcLean.Impl.Btcd.RiscV (Word State Instruction reg)
open BtcLean.Impl.ISA.Reflect

/-- The fixed data of a run. -/
structure Setting where
  /-- The named words. -/
  table : Table
  /-- The memory ranges. -/
  shapes : List Shape
  /-- The machine code. -/
  code : CodeNumeral
  /-- The address of the library function that reverses the bytes of a word. -/
  entry : Nat

namespace Setting

variable {G : Setting} {A : Assignment} {p : Permissions} {lib : Library} {s s' s'' : Snapshot}
  {u v : State} {n : Nat}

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

/-- The state fits the description, and only writable bytes have changed. -/
structure After (G : Setting) (A : Assignment) (p : Permissions) (u : State) (s : Snapshot)
    (v : State) : Prop where
  /-- The new state fits the description. -/
  holds : s.Holds G.table A G.shapes v
  /-- Bytes outside the writable ranges are unchanged. -/
  frame : ∀ x, ¬p.writable x → v.mem x = u.mem x

/-- The setting still applies after changes of writable bytes. -/
theorem Fits.after (fits : G.Fits A p lib u) (frame : ∀ x, ¬p.writable x → v.mem x = u.mem x) :
    G.Fits A p lib v :=
  { fits with
    loaded := ⟨fun i lt => by
      rw [frame _ (p.protectedCode _ (fits.loaded.executable.2 i lt))]
      exact fits.loaded.mapped i lt, fits.loaded.executable⟩ }

/-- Every state with the first description leads to one with the second. -/
def Leads (G : Setting) (s s' : Snapshot) : Prop :=
  ∀ (A : Assignment) (p : Permissions) (lib : Library) (u : State), G.Fits A p lib u →
    s.Holds G.table A G.shapes u → Served p lib (G.After A p u s') u

/-- Run a number of instructions and compare the result. -/
def check (G : Setting) (n : Nat) (s s' : Snapshot) : Bool :=
  match run G.table G.shapes G.code G.entry n s with
  | .ok r => r.fits s'
  | _ => false

/-- A successful computation proves the stretch. -/
theorem leads_of_check (h : G.check n s s' = true) : G.Leads s s' := by
  intro A p lib u fits held
  unfold check at h
  split at h
  · rename_i r eq
    exact (run_holds fits.ready fits.layout fits.loaded fits.reverses held eq).mono
      fun v ⟨last, frame⟩ => ⟨Snapshot.fits_holds h last, frame⟩
  · contradiction

/-- Consecutive stretches compose. -/
theorem Leads.trans (one : G.Leads s s') (two : G.Leads s' s'') : G.Leads s s'' := by
  intro A p lib u fits held
  refine (one A p lib u fits held).bind fun v ⟨mid, frame⟩ => ?_
  exact (two A p lib v (fits.after frame) mid).mono fun w ⟨last, frame'⟩ =>
    ⟨last, fun x out => (frame' x out).trans (frame x out)⟩

/-- The condition of a branch. -/
def condition (r : Nat → Word) : Instruction → Option Bool
  | .beq a b _ => some (reg r a == reg r b)
  | .bne a b _ => some (reg r a != reg r b)
  | .bltu a b _ => some (decide ((reg r a).toNat < (reg r b).toNat))
  | .bgeu a b _ => some (decide ((reg r b).toNat ≤ (reg r a).toNat))
  | _ => none

/-- The distance of the target of a branch. -/
def distance : Instruction → Nat
  | .beq _ _ v | .bne _ _ v | .bltu _ _ v | .bgeu _ _ v => v.toNat
  | _ => 0

/-- The address after a branch. -/
def target (G : Setting) (pc : Nat) (taken : Bool) : Nat := match G.code.fetch pc with
  | some (op, width) => match taken with
    | true => (pc + distance op) % 0x10000000000000000
    | false => pc + width
  | none => pc

/-- A branch continues at the selected target. -/
theorem branch {taken : Bool} {pc width : Nat} {op : Instruction} (fits : G.Fits A p lib u)
    (held : s.Holds G.table A G.shapes u) (at_ : s.pc = pc)
    (dec : G.code.fetch pc = some (op, width)) (even : pc % 2 = 0)
    (cond : condition u.regs op = some taken) :
    Served p lib (G.After A p u ⟨G.target pc taken, s.regs, s.cells⟩) u := by
  subst at_
  obtain ⟨fetched, low, high⟩ := CodeNumeral.fetch_holds fits.loaded.mapped dec u.regs
  rw [← held.pc] at fetched
  have size : G.code.bytes.size = G.code.size := by simp [CodeNumeral.bytes]
  have span := fits.loaded.executable
  rw [size] at span
  have part := span.field (s.pc - G.code.base) width (by omega)
  rw [← BitVec.ofNat_add, show G.code.base + (s.pc - G.code.base) = s.pc by omega,
    ← held.pc] at part
  have align : u.pc.toNat % 2 = 0 := by
    rw [held.pc, BitVec.toNat_ofNat]
    omega
  have next : ∀ v : Word, distance op = v.toNat → BitVec.ofNat 64 (G.target s.pc taken) =
      if taken then u.pc + v else u.pc + BitVec.ofNat 64 width := by
    intro v eq
    rw [target, dec, held.pc]
    cases taken
    · simp [BitVec.ofNat_add]
    · apply BitVec.eq_of_toNat_eq
      simp [eq]
  have moved : Btcd.RiscV.execute op width u =
      ⟨BitVec.ofNat 64 (G.target s.pc taken), u.regs, u.mem⟩ := by
    cases op <;> try contradiction
    all_goals
      rw [next _ rfl]
      cases cond
      rfl
  have allowed : Allowed p u.regs op := by
    cases op <;> try contradiction
    all_goals trivial
  exact .code (.single ⟨align, op, width, fetched, part, allowed, moved⟩)
    (.done ⟨⟨rfl, held.regs, held.cells⟩, fun _ _ => rfl⟩)

/-- A branch continues with a recorded state at the selected target. -/
theorem branch_to {taken : Bool} {pc width : Nat} {op : Instruction} (fits : G.Fits A p lib u)
    (held : s.Holds G.table A G.shapes u) (at_ : s.pc = pc)
    (dec : G.code.fetch pc = some (op, width)) (even : pc % 2 = 0)
    (cond : condition u.regs op = some taken) (next : G.target pc taken = s'.pc)
    (fit : s.fitsData s' = true) : Served p lib (G.After A p u s') u :=
  (branch fits held at_ dec even cond).mono fun _ ⟨last, frame⟩ =>
    have ⟨regs, cells⟩ := Snapshot.fitsData_holds fit last.regs last.cells
    ⟨⟨last.pc.trans (by rw [← next]), regs, cells⟩, frame⟩

end Setting

end BtcLean.Impl.ISA.RV64.Reflect
