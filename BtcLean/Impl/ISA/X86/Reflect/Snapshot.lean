import BtcLean.Impl.ISA.Reflect.Force
import BtcLean.Impl.ISA.Reflect.Storage
import BtcLean.Impl.ISA.X86.Machine
import BtcLean.Impl.ISA.X86.Reflect.Marks

/-!
  # Symbolic state of the x86-64 machine

  A register has the description of 8 bytes of memory, because a half of a
  vector register can hold two words. The registers 16 to 47 are the halves of
  the vector registers. Base 1 is the FS segment.

  Checked claims:
  * A write to a register changes the description of that register alone.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect

/-- The program counter, the registers, the flags and the memory of a run. -/
structure Snapshot where
  /-- The address of the next instruction. -/
  pc : Nat
  /-- The registers by number. -/
  regs : List Cell
  /-- The condition flags. -/
  flags : Marks
  /-- The cells of each memory range. -/
  cells : Cells
  deriving Repr, Inhabited, Lean.ToExpr

namespace Snapshot

/-- The contents of a register. -/
def reg (s : Snapshot) (i : Nat) : Cell := nth Cells.unknown i s.regs

/-- The contents of a register as a value. -/
def val (s : Snapshot) (i : Nat) : Value := (s.reg i).load

/-- Replace the contents of a register. -/
def put (s : Snapshot) (i : Nat) (c : Cell) : Snapshot :=
  c.force fun c => ⟨s.pc, update c i s.regs, s.flags, s.cells⟩

/-- Replace eight bytes of memory. -/
def set (s : Snapshot) (q : Place) (c : Cell) : Snapshot :=
  c.force fun c => ⟨s.pc, s.regs, s.flags, s.cells.set q c⟩

/-- Replace the flags. -/
def mark (s : Snapshot) (m : Marks) : Snapshot := ⟨s.pc, s.regs, m, s.cells⟩

/-- Go to an address. -/
def goto (s : Snapshot) (pc : Nat) : Snapshot := forceNat pc fun pc =>
  ⟨pc, s.regs, s.flags, s.cells⟩

/-- The registers have the described contents. -/
def Registers (t : Table) (A : Assignment) (r : Nat → Word) (s : Snapshot) : Prop :=
  ∀ i, (s.reg i).Holds t A (r i)

variable {t : Table} {A : Assignment} {r : Nat → Word} {s : Snapshot} {c : Cell} {x : Word}

/-- A write to a register changes its description alone. -/
theorem put_regs (held : s.Registers t A r) (new : c.Holds t A x) (d : Nat) :
    (s.put d c).Registers t A (X86.put r d x) := by
  intro i
  rw [put, Cell.force_eq]
  change (nth Cells.unknown i (update c d s.regs)).Holds t A (X86.put r d x i)
  rw [X86.put_apply]
  rcases nth_update Cells.unknown c i d s.regs with ⟨eq, ne⟩ | ⟨rfl, new' | top⟩
  · rw [eq, ite_eq_right ne]
    exact held i
  · rw [new', ite_eq_left rfl]
    exact new
  · rw [top]
    trivial

/-- The second description follows from the first, except for the program
counter and the flags. -/
def fitsData (s s' : Snapshot) : Bool :=
  (List.range 49).all (fun i => (s.reg i).fits (s'.reg i)) && s'.regs.length.beq 49 &&
    s.cells.fits s'.cells

/-- The second description follows from the first. -/
def fits (s s' : Snapshot) : Bool := s.pc.beq s'.pc && s.flags.fits s'.flags && s.fitsData s'

end Snapshot

end BtcLean.Impl.ISA.X86.Reflect
