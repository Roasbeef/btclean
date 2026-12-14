import BtcLean.Impl.ISA.RV64.EvalDupTransfer

/-!
  # Calling the RV64 stack growth helper after OP_DUP

  The two copy paths load the stack bounds at different points.
  Both publish the temporary's end before testing for spare room.

  Checked claims:
  * Each path publishes exactly the copied length.
  * For a full stack the call passes the current end and the
    temporary vector, with the actual link back to EvalScript.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (writeWord)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

/-- Just before the capacity test, the loaded stack pointers are
in s10 and a3. Only the temporary's end has advanced. -/
def Published (base ptr finish limit : Word) (n : Nat)
    (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 4732 ∧ LoopRegs r t.regs ∧ t.regs 26 = finish ∧ t.regs 13 = limit ∧
    t.mem = store64 m (r 2 + 656) (ptr + word n)

variable {finish limit : Word}

/-- After the byte store the interpreter uses both preserved
stack pointers and advances the temporary's end. -/
theorem inlineEnd (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (write : Span p.writable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (held : LoopRegs r regs) (dst : regs 15 = ptr) (len : regs 20 = word n)
    (endPtr : regs 26 = finish) (capacity : regs 13 = limit) :
    CheckedArrives p ⟨base + 4726, regs, m⟩ (Published base ptr finish limit n r m) := by
  rv_window mapped ex
  rw [held 2 (by decide), dst, len]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, ?_, endPtr, capacity, rfl⟩
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

/-- On return from memmove the interpreter reloads the stack
bounds and advances the temporary's end by the copied length. -/
theorem bulkEnd (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (write : Span p.writable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (endPtr : readLE m (r 9 + 8) 8 = finish) (capacity : readLE m (r 9 + 16) 8 = limit)
    (held : LoopRegs r regs) (dst : regs 10 = ptr) (len : regs 20 = word n) :
    CheckedArrives p ⟨base + 4718, regs, m⟩ (Published base ptr finish limit n r m) := by
  rv_window mapped ex
  rw [held 9 (by decide), held 2 (by decide), dst, len, endPtr, capacity]
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    Spend.rvSlot write aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, ?_, rfl, rfl, rfl⟩
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

/-- A full stack selects the same linked growth helper as a data
push, this time with the OP_DUP temporary as the source. -/
theorem growCall (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (held : LoopRegs r regs) (endPtr : regs 26 = finish) (capacity : regs 13 = finish) :
    CheckedArrives p ⟨base + 4732, regs, m⟩ (fun t =>
      t.pc = base + -0x4b752 ∧ t.regs 1 = base + 4752 ∧ t.regs 10 = r 9 ∧
      t.regs 11 = finish ∧ t.regs 12 = r 2 + 648 ∧ LoopRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [endPtr, capacity, ite_eq_left (by simp)]
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, held 9 (by decide), capacity, ?_, ?_, rfl⟩
  · exact congrArg (· + 648) (held 2 (by decide))
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.Eval.Dup
