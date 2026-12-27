import BtcLean.Impl.ISA.X86.Chain.Go.Leaf

/-!
  # The registers of a running Go function on x86-64

  Every Go function relies on the stack pointer, on the goroutine in R14, on a zero in
  XMM15 and on a clear direction flag.

  Checked claims:
  * `HoldRegs.back`: a callee returns with these registers.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open Wide Go

/-- The stack pointer is `sp`, and the other fixed registers have their values. -/
structure HoldRegs (G : Program) (sp : Word) (q : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : q 4 = sp
  /-- The goroutine. -/
  thread : q 14 = G.thread
  /-- The low half of the zero register. -/
  low : q 46 = 0#64
  /-- The high half of the zero register. -/
  high : q 47 = 0#64
  /-- The direction flag is clear. -/
  forward : Forward q

variable {G : Program} {sp : Word} {q r : Nat → Word}

/-- A callee returns with these registers. The return address is popped. -/
theorem HoldRegs.back (h : HoldRegs G sp r) (top : q 4 = r 4 + 8#64) (same : Keeps savedGo q r)
    (forward : Forward q) : HoldRegs G (sp + 8#64) q where
  top := by rw [top, h.top]
  thread := (same 14 (by decide)).trans h.thread
  low := (same 46 (by decide)).trans h.low
  high := (same 47 (by decide)).trans h.high
  forward := forward

/-- Prove `HoldRegs` for the current registers. -/
macro (name := holdRegsTactic) "hold_regs" : tactic => `(tactic|
  (constructor <;>
    (try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
      BitVec.add_zero, Forward]) <;>
    first
      | done
      | with_reducible assumption
      | with_reducible rfl
      | (x_side; done)))

end BtcLean.Impl.ISA.X86.Chain
