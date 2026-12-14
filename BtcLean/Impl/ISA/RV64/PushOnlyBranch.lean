import BtcLean.Impl.ISA.RV64.PushOnlyIteration

/-!
  # Continuing or failing the RV64 push-only scan

  The scanner examines the opcode only after a successful read.
  When Next returns zero, the error interface distinguishes an
  exhausted script from a truncated push.

  Checked claims:
  * A successful push returns to the loop test with the same memory.
  * The linked error table leads to a false return through the saved link.
-/

namespace BtcLean.Impl.ISA.RV64.PushOnly

open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Scan (Returned)

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp ra g data : Word} {bytes : List UInt8}

/-- The scanner consumes the current push opcode and reaches its
next loop test without changing memory or the caller registers. -/
theorem advance (h : Access p sp g data bytes)
    (mapped : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m) (stack : r 2 = sp)
    (yes : r 10 = 1)
    (op : UInt8) (ptr : readLE m (sp + 56) 8 = record btcdRV64OpcodesBase op)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (le : op.toNat ≤ 0x60) :
    CheckedArrives p ⟨btcdRV64PushOnlyBase + 112, r, m⟩ (fun t =>
      t.pc = btcdRV64PushOnlyBase + 106 ∧ t.regs 2 = sp ∧ t.regs 5 = sp + 16 ∧
      t.regs 27 = r 27 ∧ t.mem = m) := by
  have ex := h.scan
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  obtain ⟨opcode, _⟩ := live.2 op
  rw [stack, ptr, readByte m (record _ _), opcode]
  refine ⟨Spend.rvSlot h.read h.aligned (by decide) (by decide) (by decide),
    h.opcode op, ?_⟩
  have eq : (op.toBitVec.zeroExtend 64).toNat = op.toNat := by
    exact BitVec.toNat_setWidth_of_le (by decide)
  rw [eq, show (96 : Word).toNat = 96 by decide]
  rw [ite_eq_left (decide_eq_true le)]
  rv_block mapped 106
  exact ⟨_, .refl, rfl, stack, by simp [put_apply, stack], rfl, rfl⟩

/-- When Next returns false the scanner restores its caller and
returns zero when the tokenizer holds the linked error table. -/
theorem returnError (h : Access p sp g data bytes)
    (mapped : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m) (stack : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra) (stop : r 10 = 0)
    (failed : readLE m (sp + 88) 8 = btcdRV64ErrorITabBase) :
    RunToRet (some p) ⟨btcdRV64PushOnlyBase + 112, r, m⟩
      (Returned sp ra (r 27) (fun out => out = m) false) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64PushOnlyBase btcdRV64PushOnly.size) :=
    Need.some.mpr h.scan
  rv_block mapped
  rw [stop, ite_eq_left (by decide)]
  rv_block mapped
  rw [stack, saved, even, failed]
  exact ⟨Spend.rvSlot h.read h.aligned (by decide) (by decide) (by decide),
    ⟨h.aligned, by simpa using h.read.field 0 8 (by decide)⟩,
     rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.PushOnly
