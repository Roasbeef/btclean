import BtcLean.Impl.ISA.Reflect.Force
import BtcLean.Impl.ISA.Reflect.Storage

/-!
  # Symbolic state of the RV64 machine

  Checked claims:
  * A write to a register changes the description of that register alone.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect

/-- The program counter, the registers and the memory of a run. -/
structure Snapshot where
  /-- The address of the next instruction. -/
  pc : Nat
  /-- The integer registers by number. The entry for register 0 is not used. -/
  regs : List Value
  /-- The cells of each memory range. -/
  cells : Cells
  deriving Repr, Inhabited, Lean.ToExpr

namespace Snapshot

/-- The contents of a register. Register 0 is always zero. -/
def reg (s : Snapshot) (i : Nat) : Value := match i with
  | 0 => .addr 0 0
  | i + 1 => nth .top (i + 1) s.regs

/-- Move to the instruction after `width` bytes and write a register. -/
def put (s : Snapshot) (width i : Nat) (v : Value) : Snapshot := match i with
  | 0 => ⟨s.pc + width, s.regs, s.cells⟩
  | i + 1 => ⟨s.pc + width, update v (i + 1) s.regs, s.cells⟩

/-- The registers have the described contents. -/
def Registers (t : Table) (A : Assignment) (r : Nat → Word) (s : Snapshot) : Prop :=
  ∀ i, (s.reg i).Holds t A (Btcd.RiscV.reg r i)

variable {t : Table} {A : Assignment} {r : Nat → Word} {s : Snapshot} {v : Value} {x : Word}

/-- A write to a register changes its description alone. -/
theorem put_regs (held : s.Registers t A r) (new : v.Holds t A x) (width d : Nat) :
    (s.put width d v).Registers t A (Btcd.RiscV.put r d x) := by
  cases d with
  | zero => exact held
  | succ d =>
    intro i
    cases i with
    | zero => exact held 0
    | succ i =>
      change (nth .top (i + 1) (update v (d + 1) s.regs)).Holds t A
        (Btcd.RiscV.put r (d + 1) x (i + 1))
      rw [Btcd.RiscV.put_apply, ite_eq_right (Nat.succ_ne_zero d)]
      rcases nth_update .top v (i + 1) (d + 1) s.regs with ⟨eq, ne⟩ | ⟨eq, new' | top⟩
      · rw [eq, ite_eq_right ne]
        exact held (i + 1)
      · rw [new', ite_eq_left eq]
        exact new
      · rw [top]
        trivial

/-- The second description follows from the first, except for the program
counter. -/
def fitsData (s s' : Snapshot) : Bool :=
  (List.range 32).all (fun i => (s.reg i).fits (s'.reg i)) && s'.regs.length.beq 32 &&
    s.cells.fits s'.cells

/-- The second description follows from the first. -/
def fits (s s' : Snapshot) : Bool := s.pc.beq s'.pc && s.fitsData s'

end Snapshot

end BtcLean.Impl.ISA.RV64.Reflect
