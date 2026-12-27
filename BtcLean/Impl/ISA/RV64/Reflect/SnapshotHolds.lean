import BtcLean.Impl.ISA.RV64.Reflect.Snapshot

/-!
  # States of the RV64 machine that fit a description

  Checked claims:
  * A state that fits a description fits every weaker one.
  * After an instruction that writes one register, the state fits the changed
    description.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect.Snapshot

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Reflect

/-- The machine state fits the description. -/
structure Holds (t : Table) (A : Assignment) (shapes : List Shape) (u : State)
    (s : Snapshot) : Prop where
  /-- The program counters agree. -/
  pc : u.pc = BitVec.ofNat 64 s.pc
  /-- Every register fits. -/
  regs : s.Registers t A u.regs
  /-- Every memory range fits. -/
  cells : s.cells.Holds t A shapes u.mem

variable {t : Table} {A : Assignment} {shapes : List Shape} {s : Snapshot} {v : Value} {x : Word}
  {u : State}

private theorem nth_outside : ∀ (l : List Value) (i : Nat), l.length ≤ i → nth .top i l = .top
  | [], i, _ => by cases i <;> rfl
  | _ :: rest, i + 1, h => nth_outside rest i (by simpa using h)

/-- Weaker descriptions of the registers and the memory. -/
theorem fitsData_holds {s' : Snapshot} (h : s.fitsData s' = true)
    (regs : s.Registers t A u.regs) (cells : s.cells.Holds t A shapes u.mem) :
    s'.Registers t A u.regs ∧ s'.cells.Holds t A shapes u.mem := by
  rw [fitsData, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i => ?_, Cells.fits_holds h.2 cells⟩
  by_cases lt : i < 32
  · exact Value.fits_holds (h.1.1 i (List.mem_range.mpr lt)) (regs i)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) (by omega)
    change (nth .top (i + 1) s'.regs).Holds _ _ _
    rw [nth_outside _ _ (by rw [Nat.eq_of_beq_eq_true h.1.2]; omega)]
    trivial

/-- A weaker description fits the same state. -/
theorem fits_holds {s' : Snapshot} (h : s.fits s' = true) (held : s.Holds t A shapes u) :
    s'.Holds t A shapes u := by
  rw [fits, Bool.and_eq_true] at h
  obtain ⟨regs, cells⟩ := fitsData_holds h.2 held.regs held.cells
  exact ⟨by rw [held.pc, Nat.eq_of_beq_eq_true h.1], regs, cells⟩

/-- The state after an instruction that writes one register. -/
theorem put_holds (held : s.Holds t A shapes u) (new : v.Holds t A x) (width d : Nat) :
    (s.put width d v).Holds t A shapes
      ⟨u.pc + BitVec.ofNat 64 width, Btcd.RiscV.put u.regs d x, u.mem⟩ where
  pc := by cases d <;> simp [put, held.pc, BitVec.ofNat_add]
  regs := put_regs held.regs new width d
  cells := by cases d <;> exact held.cells

end BtcLean.Impl.ISA.RV64.Reflect.Snapshot
