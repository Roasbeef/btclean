import BtcLean.Impl.ISA.X86.Reflect.Snapshot

/-!
  # States of the x86-64 machine that fit a description

  Checked claims:
  * A state that fits a description fits every weaker one.
  * After a write to a register, the state fits the changed description.
-/

namespace BtcLean.Impl.ISA.X86.Reflect.Snapshot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Reflect

/-- The machine state fits the description. -/
structure Holds (t : Table) (A : Assignment) (shapes : List Shape) (u : State)
    (s : Snapshot) : Prop where
  /-- The program counters agree. -/
  pc : u.pc = BitVec.ofNat 64 s.pc
  /-- Every register fits. -/
  regs : s.Registers t A u.regs
  /-- The flags fit. -/
  flags : s.flags.Holds u.flags
  /-- Every memory range fits. -/
  cells : s.cells.Holds t A shapes u.mem
  /-- The FS segment starts at base 1. -/
  segment : u.fsBase = A.base 1

variable {t : Table} {A : Assignment} {shapes : List Shape} {s : Snapshot} {c : Cell} {x : Word}
  {u : State}

private theorem nth_outside : ∀ (l : List Cell) (i : Nat), l.length ≤ i →
    nth Cells.unknown i l = Cells.unknown
  | [], i, _ => by cases i <;> rfl
  | _ :: rest, i + 1, h => nth_outside rest i (by simpa using h)

/-- Weaker descriptions of the registers and the memory. -/
theorem fitsData_holds {s' : Snapshot} (h : s.fitsData s' = true)
    (regs : s.Registers t A u.regs) (cells : s.cells.Holds t A shapes u.mem) :
    s'.Registers t A u.regs ∧ s'.cells.Holds t A shapes u.mem := by
  rw [fitsData, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i => ?_, Cells.fits_holds h.2 cells⟩
  by_cases lt : i < 49
  · exact Cell.fits_holds (h.1.1 i (List.mem_range.mpr lt)) (regs i)
  · rw [reg, nth_outside _ _ (by rw [Nat.eq_of_beq_eq_true h.1.2]; omega)]
    trivial

/-- A weaker description fits the same state. -/
theorem fits_holds {s' : Snapshot} (h : s.fits s' = true) (held : s.Holds t A shapes u) :
    s'.Holds t A shapes u := by
  rw [fits, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨regs, cells⟩ := fitsData_holds h.2 held.regs held.cells
  exact ⟨by rw [held.pc, Nat.eq_of_beq_eq_true h.1.1], regs, Marks.fits_holds h.1.2 held.flags,
    cells, held.segment⟩

/-- The state after a write to a register. -/
theorem put_holds (held : s.Holds t A shapes u) (new : c.Holds t A x) (d : Nat) :
    (s.put d c).Holds t A shapes { u with regs := X86.put u.regs d x } := by
  have regs := put_regs held.regs new d
  rw [put, Cell.force_eq] at regs ⊢
  exact ⟨held.pc, regs, held.flags, held.cells, held.segment⟩

/-- The state with other flags. -/
theorem mark_holds {m : Marks} {f : Flags} (held : s.Holds t A shapes u) (new : m.Holds f) :
    (s.mark m).Holds t A shapes { u with flags := f } :=
  ⟨held.pc, held.regs, new, held.cells, held.segment⟩

/-- The state at another address. -/
theorem goto_holds {pc : Nat} (held : s.Holds t A shapes u) (new : x = BitVec.ofNat 64 pc) :
    (s.goto pc).Holds t A shapes { u with pc := x } := by
  rw [goto, forceNat_eq]
  exact ⟨new, held.regs, held.flags, held.cells, held.segment⟩

/-- The state with another memory. -/
theorem set_holds {q : Place} {m : Memory} (held : s.Holds t A shapes u)
    (new : (s.cells.set q c).Holds t A shapes m) :
    (s.set q c).Holds t A shapes { u with mem := m } := by
  rw [set, Cell.force_eq]
  exact ⟨held.pc, held.regs, held.flags, new, held.segment⟩

/-- The contents of a register as a value. -/
theorem val_holds (held : s.Holds t A shapes u) (i : Nat) : (s.val i).Holds t A (u.regs i) :=
  Cell.load_holds (held.regs i)

end BtcLean.Impl.ISA.X86.Reflect.Snapshot
