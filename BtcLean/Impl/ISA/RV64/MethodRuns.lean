import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.Tactic

/-!
  # The registers of a stack method on RV64

  Between two calls a Go routine relies on the program counter, the stack
  pointer and the goroutine in register 27.

  Checked claim: two blocks in a row are one checked path.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State)

/-- The registers that a Go routine keeps between two calls. -/
structure Runs (pc sp g : Word) (s : State) : Prop where
  /-- The program counter. -/
  pc : s.pc = pc
  /-- The stack pointer. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = g

variable {p : Permissions} {s : State} {post mid : State → Prop}

/-- A block that starts at a known counter. -/
theorem from_pc {a : Word} (at_ : s.pc = a) (run : CheckedArrives p ⟨a, s.regs, s.mem⟩ post) :
    CheckedArrives p s post := by
  obtain ⟨pc, r, m⟩ := s
  obtain rfl : pc = a := at_
  exact run

/-- Two checked paths in a row. -/
theorem arrives_bind (h : CheckedArrives p s mid) (next : ∀ t, mid t → CheckedArrives p t post) :
    CheckedArrives p s post := by
  obtain ⟨t, path, ok⟩ := h
  obtain ⟨u, rest, done⟩ := next t ok
  exact ⟨u, path.trans rest, done⟩

end BtcLean.Impl.ISA.RV64.Method
