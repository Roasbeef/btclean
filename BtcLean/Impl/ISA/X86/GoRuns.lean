import BtcLean.Impl.ISA.X86.Served

/-!
  # The registers of a running Go routine on x86-64

  Between two calls a Go routine relies on four registers: the program
  counter, the stack pointer, the goroutine in R14 and the zero in XMM15.

  Checked claims:
  * The facts depend only on these registers.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The registers that a Go routine keeps between two calls. -/
structure Runs (pc sp g : Word) (s : State) : Prop where
  /-- The program counter. -/
  pc : s.pc = pc
  /-- The stack pointer. -/
  stack : s.regs 4 = sp
  /-- The goroutine. -/
  thread : s.regs 14 = g
  /-- The low half of the zero register. -/
  low : s.regs 46 = 0
  /-- The high half of the zero register. -/
  high : s.regs 47 = 0

/-- The registers `q` hold the same values as `r` where a routine relies on
them. -/
def Keeps (q r : Nat → Word) : Prop :=
  q 4 = r 4 ∧ q 14 = r 14 ∧ q 46 = r 46 ∧ q 47 = r 47

variable {s t : State} {a b sp g : Word} {q r u : Nat → Word}

/-- Two steps keep the registers. -/
theorem Keeps.trans (h : Keeps q r) (k : Keeps u q) : Keeps u r :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.trans h.2.2.2⟩

/-- The next state keeps the registers. -/
theorem Runs.next (h : Runs a sp g s) (pc : t.pc = b) (same : Keeps t.regs s.regs) :
    Runs b sp g t :=
  ⟨pc, same.1.trans h.stack, same.2.1.trans h.thread, same.2.2.1.trans h.low,
    same.2.2.2.trans h.high⟩

end BtcLean.Impl.ISA.X86
