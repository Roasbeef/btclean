import BtcLean.Impl.ISA.RV64.EvalDupRequest

/-!
  # The RV64 Core OP_HASH160 allocation request

  The handler is shared by five hash opcodes. For OP_HASH160 the
  length selection takes the 20-byte branch. The operand is the
  final slot of the three-item stack produced by OP_DUP.

  Checked claims:
  * The handler selects the last slot and clears a local vector.
  * The checked code calls operator new for 20 bytes with a link
    to the next instruction and preserves the loop registers.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Hash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open Payload.Spare (writeWord)

set_option maxRecDepth 65536

variable {p : Permissions} {base array : Word} {r : Nat → Word} {m : Memory}

/-- With three occupied slots and opcode 169 in the dispatch
register, the linked handler selects slot two, clears its output
header and requests 20 bytes from operator new. -/
theorem request (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (write : Span p.writable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (bottom : readLE m (r 9) 8 = array)
    (finish : readLE m (r 9 + 8) 8 = array + 72) (op : r 11 = 169) :
    CheckedArrives p ⟨base + 1630, r, m⟩ (fun t =>
      t.pc = base + 0x20f6be ∧ t.regs 1 = base + 1714 ∧ t.regs 10 = 20 ∧
      t.regs 20 = array + 48 ∧ t.regs 8 = 20 ∧ t.regs 25 = 20 ∧
      Dup.LoopRegs r t.regs ∧ t.mem = StackCopy.clearHeader m (r 2 + 816)) := by
  rv_window mapped ex
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    ⟨sa, by simpa using stack.field 0 8 (by decide)⟩, ?_⟩
  rw [bottom, finish, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [show array + 72 - array = 72 by rw [BitVec.add_comm, BitVec.add_sub_cancel],
    ite_eq_left (by decide)]
  rv_window mapped ex
  rw [op, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [op, ite_eq_right (by decide)]
  rv_window mapped ex
  rv_window mapped ex
  rv_window mapped ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) mapped ?_
  intro first
  rv_window first ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) first ?_
  intro second
  rv_window second ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) second ?_
  intro cleared
  rv_window cleared ex
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl
  rw [StackCopy.clearHeader, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.RV64.Eval.Hash
