import BtcLean.Impl.ISA.RV64.EvalDupRequest

/-!
  # The RV64 equality handler selects the last two slots

  The commitment push fills the four-slot array. Core computes the
  depth with the linked inverse of three before reading either operand.

  Checked claims:
  * Four occupied slots pass both linked bounds checks.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Equal

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Dup (LoopRegs)

set_option maxRecDepth 65536

variable {p : Permissions} {base array a b : Word}
  {r regs : Nat → Word} {m : Memory} {s t : State}

/-- With four occupied slots there are two operands. The linked
depth test leaves the array start, end, and its length in bytes
in the registers used to select the operands. -/
theorem select (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (first : readLE m (r 9) 8 = array)
    (finish : readLE m (r 9 + 8) 8 = array + 96)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8) :
    CheckedArrives p ⟨base + 1994, r, m⟩ (fun t =>
      t.pc = base + 6162 ∧ t.regs 25 = array ∧ t.regs 26 = array + 96 ∧
      t.regs 15 = 96 ∧ t.regs 20 = 0xaaaaaaaaaaaaaaab ∧
      LoopRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    ⟨sa, by simpa using stack.field 0 8 (by decide)⟩, read, ?_⟩
  rw [finish, first, StackMove.inverse inv, BitVec.add_comm array, BitVec.add_sub_cancel]
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right, ite_true]

end BtcLean.Impl.ISA.RV64.Eval.Equal
