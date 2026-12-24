import BtcLean.Impl.ISA.X86.CoreShaBack

/-!
  # A control point between x86-64 calls

  Between calls a routine keeps its live values in the registers that a
  SysV callee restores. A site records them with the program counter,
  the stack pointer, the thread base and the direction flag. It says
  nothing about memory.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)

/-- RBX, RBP and R12 to R15. -/
def calleeSaved : List Nat := [3, 5, 12, 13, 14, 15]

/-- The routine is at `pc` with stack pointer `sp` and the callee-saved
registers of `g`. -/
structure CallSite (sp fs : Word) (g : Nat → Word) (pc : Word) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = pc
  /-- The stack pointer. -/
  top : t.regs 4 = sp
  /-- The callee-saved registers. -/
  kept : ∀ j ∈ calleeSaved, t.regs j = g j
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false

/-- The six callee-saved registers one by one. -/
theorem calleeSaved_all {q : Nat → Prop} :
    (∀ j ∈ calleeSaved, q j) ↔ q 3 ∧ q 5 ∧ q 12 ∧ q 13 ∧ q 14 ∧ q 15 := by
  simp [calleeSaved]

end BtcLean.Impl.ISA.X86
