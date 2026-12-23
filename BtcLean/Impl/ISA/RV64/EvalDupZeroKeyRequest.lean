import BtcLean.Impl.ISA.RV64.EvalDupGrowCall

/-!
  # Duplicating an empty stack item on RV64

  With equal source cursors the interpreter clears the temporary
  and bypasses the payload allocator before testing stack capacity.

  Checked claims:
  * A null top slot supplies three null cursors for the temporary.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (writeWord)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

set_option maxHeartbeats 2200000 in
-- Decode both branches and the six temporary header stores in one trace.
/-- At a null top slot the three clears and the equal-length branch
rejoin the copy test with all three temporary cursors null. -/
theorem requestNull (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (write : Span p.writable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (bottom : readLE m (r 9) 8 = array) (finish : readLE m (r 9 + 8) 8 = slot + 24)
    (live : slot + 24 ≠ array) (read : Span p.readable slot 24) (wa : slot.toNat % 8 = 0)
    (start : readLE m slot 8 = 0) (input : readLE m (slot + 8) 8 = 0) :
    CheckedArrives p ⟨base + 4600, r, m⟩ (fun t =>
      t.pc = base + 4688 ∧ LoopRegs r t.regs ∧ t.regs 8 = slot ∧ t.regs 15 = 0 ∧
      t.mem = prepare (StackCopy.clearHeader m (r 2 + 648)) (r 2) 0 0) := by
  rv_window mapped ex
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    ⟨sa, by simpa using stack.field 0 8 (by decide)⟩, ?_⟩
  rw [bottom, finish, ite_eq_left (by simpa using live)]
  rv_window mapped ex
  have positive : slot + 24 - array ≠ 0 := by
    intro eq
    apply live
    rw [← BitVec.sub_add_cancel (slot + 24) array, eq]
    exact BitVec.zero_add array
  rw [ite_eq_left (by simpa using positive)]
  rv_window mapped ex
  have top : array + (slot + 24 - array + -24) = slot := by
    rw [← BitVec.add_assoc, BitVec.add_comm array, BitVec.sub_add_cancel, BitVec.add_assoc]
    exact BitVec.add_zero _
  have next : array + (slot + 24 - array + (-24 + 8)) = slot + 8 := by
    rw [← BitVec.add_assoc (slot + 24 - array), ← BitVec.add_assoc, top]
  rw [top, next]
  refine ⟨⟨wa, by simpa using read.field 0 8 (by decide)⟩,
    Spend.rvSlot read wa (by decide) (by decide) (by decide), ?_⟩
  rw [input, start]
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) mapped ?_
  intro first
  rv_window first ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) first ?_
  intro second
  rv_window second ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) second ?_
  intro cleared
  rv_window cleared ex
  rv_window cleared ex
  rv_window cleared ex
  rw [show (11068#64 + -6394) = 4674#64 from by decide]
  rv_window cleared ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) cleared ?_
  intro beginPtr
  rv_window beginPtr ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) beginPtr ?_
  intro limitPtr
  rv_window limitPtr ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) limitPtr ?_
  intro written
  refine ⟨_, .refl, rfl, ?_, rfl, rfl, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl
  rw [StackCopy.clearHeader, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.RV64.Eval.Dup
