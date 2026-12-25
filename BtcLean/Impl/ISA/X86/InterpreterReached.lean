import BtcLean.Impl.ISA.X86.InterpreterSite

/-!
  # A point inside a handler of EvalScript on x86-64

  Checked claims:
  * `Reached.next`: a point without changes in memory follows from the same
    registers.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The code has reached the instruction with this offset. The registers that
a call keeps have the values of `g`. -/
structure Reached (fs sp : Word) (g : Nat → Word) (pc : Nat) (m : Memory) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = evalEntry + BitVec.ofNat 64 pc
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The stack pointer. -/
  top : t.regs 4 = sp
  /-- The registers that a call keeps. -/
  kept : ∀ j ∈ calleeSaved, t.regs j = g j
  /-- The memory. -/
  mem : t.mem = m

variable {fs sp : Word} {g g' : Nat → Word} {pc : Nat} {m : Memory} {t : State}

/-- The registers can have another name. -/
theorem Reached.next (h : Reached fs sp g pc m t) (same : ∀ j ∈ calleeSaved, g j = g' j) :
    Reached fs sp g' pc m t :=
  { h with kept := fun j mem => (h.kept j mem).trans (same j mem) }

end BtcLean.Impl.ISA.X86.Interpreter
