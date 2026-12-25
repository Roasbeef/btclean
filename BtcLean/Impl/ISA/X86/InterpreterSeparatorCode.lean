import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterClosedWord

/-!
  # The code of OP_CODESEPARATOR on x86-64

  The handler has two notes to make: the place of the next byte for the
  ECDSA signature hash, and the position of the opcode for Taproot. The
  second one is in the execution data of the caller.

  Checked claims:
  * In a branch that runs, the handler stores both numbers and goes back to
    the loop.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp exec cursor altHi altLo : Word}
  {r : Nat → Word} {f : Flags} {n : Nat}

/-- OP_CODESEPARATOR stores the two numbers. -/
theorem separatorStore (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (low : r 0 = altLo) (high : r 2 = altHi)
    (closed : readLE m (sp + 112#64) 4 = 4294967295#64)
    (at_ : readLE m (sp + 184#64) 8 = cursor) (here : readLE m (sp + 108#64) 4 = word n)
    (small : n < 2 ^ 32)
    (execAt : readLE m (sp + 80#64) 8 = exec) (write : UserSpan p.writable (exec + 36#64) 4) :
    CheckedArrives p ⟨evalEntry + 1184, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 652 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧
      t.mem = storeLE 4 (storeLE 8 m (sp + 88#64) cursor) (exec + 36#64) (word n)) := by
  refine enterPiece .loop 694 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  x86_steps 1 code ex room [frame, closed, noneLow, noneSame, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_steps 3 code ex room [frame, at_, here, execAt, low, high, Counts.low small]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
    rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
