import BtcLean.Impl.ISA.RV64.EvalDupRequest

/-!
  # Read two operands in the RV64 equality handler

  The two 24-byte headers describe the digest and commitment.
  The handler checks their lengths before calling the library stub.

  Checked claims:
  * The call passes each start pointer and the common 20-byte length.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Equal

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Dup (LoopRegs)

set_option maxRecDepth 65536

variable {p : Permissions} {base array a b : Word}
  {r regs : Nat → Word} {m : Memory} {s t : State}

set_option maxHeartbeats 1200000 in
-- Check both vector loads and follow the branches through the linked call.
/-- The handler loads both ranges from their occupied slots and
passes the lower range first. The linked branch selects memcmp
with the exact nonzero length. -/
theorem arguments (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (span : Span p.readable array 96) (aligned : array.toNat % 8 = 0)
    (first : readLE m (array + 48#64) 8 = a)
    (finish : readLE m (array + 56#64) 8 = a + 20)
    (second : readLE m (array + 72#64) 8 = b)
    (limit : readLE m (array + 80#64) 8 = b + 20)
    (held : LoopRegs r regs) (bottom : regs 25 = array) (endAt : regs 26 = array + 96)
    (total : regs 15 = 96) :
    CheckedArrives p ⟨base + 6162, regs, m⟩ (fun t =>
      t.pc = base + -0x5e82c0 ∧ t.regs 1 = base + 11180 ∧ t.regs 10 = a ∧
      t.regs 11 = b ∧ t.regs 12 = 20 ∧ t.regs 25 = array ∧ t.regs 26 = array + 96 ∧
      t.regs 20 = regs 20 ∧ LoopRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  simp only [total, bottom, ← BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [BitVec.add_comm 72#64 array, BitVec.add_comm 48#64 array]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot span aligned (by decide) (by decide) (by decide),
    Spend.rvSlot span aligned (by decide) (by decide) (by decide),
    Spend.rvSlot span aligned (by decide) (by decide) (by decide),
    Spend.rvSlot span aligned (by decide) (by decide) (by decide), ?_⟩
  rw [first, finish, second, limit, BitVec.add_comm a, BitVec.add_comm b,
    BitVec.add_sub_cancel, BitVec.add_sub_cancel, ite_eq_right (by decide)]
  rv_window mapped ex
  rv_window mapped ex
  rv_window mapped ex
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, bottom, endAt, rfl, ?_, rfl⟩
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.Eval.Equal
