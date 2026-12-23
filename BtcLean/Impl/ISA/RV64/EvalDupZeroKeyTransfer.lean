import BtcLean.Impl.ISA.RV64.EvalDupRelease

/-!
  # Copying an empty stack item on RV64

  Empty items require no payload reads or writes.

  Checked claims:
  * The copy path tests the stack capacity without moving any bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (writeWord)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

variable {finish : Word}

/-- A zero-length transfer rejoins the capacity test directly. -/
theorem transferNull (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (write : Span p.writable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (endPtr : readLE m (r 9 + 8) 8 = finish) (capacity : readLE m (r 9 + 16) 8 = finish)
    (access : Span p.readable slot 24) (wa : slot.toNat % 8 = 0)
    (start : readLE m slot 8 = 0) (input : readLE m (slot + 8) 8 = 0)
    (held : LoopRegs r regs) (cursor : regs 8 = slot) (dest : regs 15 = 0) :
    CheckedArrives p ⟨base + 4688, regs, m⟩ (fun t =>
      t.pc = base + -0x4b752 ∧ t.regs 1 = base + 4752 ∧ t.regs 10 = r 9 ∧
      t.regs 11 = finish ∧ t.regs 12 = r 2 + 648 ∧ LoopRegs r t.regs ∧
      t.mem = store64 m (r 2 + 656) 0) := by
  rv_window mapped ex
  rw [cursor]
  refine ⟨⟨wa, by simpa using access.field 0 8 (by decide)⟩,
    Spend.rvSlot access wa (by decide) (by decide) (by decide), ?_⟩
  rw [input, start, ite_eq_right (by decide)]
  rv_window mapped ex
  rv_window mapped ex
  rw [held 9 (by decide)]
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    Spend.rvSlot stack sa (by decide) (by decide) (by decide), ?_⟩
  rw [endPtr, capacity]
  rv_window mapped ex
  rw [dest, held 2 (by decide)]
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) mapped ?_
  intro written
  rv_window written ex
  rw [ite_eq_right (by simp)]
  rv_window written ex
  rw [show 12746#64 + -8006 = 4740#64 by decide]
  rv_window written ex
  refine ⟨_, .refl, rfl, rfl, held 9 (by decide), rfl, ?_, ?_, rfl⟩
  · exact congrArg (· + 648) (held 2 (by decide))
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

/-- A null start pointer at helper return bypasses sized deletion. -/
theorem resumeNull (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (held : LoopRegs r regs) (head : readLE m (r 2 + 648) 8 = 0) :
    CheckedArrives p ⟨base + 4752, regs, m⟩ (fun t =>
      t.pc = base + 460 ∧ LoopRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [held 2 (by decide)]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [head, ite_eq_right (by simp)]
  rv_window mapped ex
  refine ⟨_, .refl, rfl, ?_, rfl⟩
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right, ite_true]

end BtcLean.Impl.ISA.RV64.Eval.Dup
