import BtcLean.Impl.ISA.RV64.PushOnlyEntry

/-!
  # Testing one RV64 push-only opcode

  The scanner calls Next before testing the opcode. At exhaustion
  it reads the tokenizer error field to decide the return value.

  Checked claims:
  * The call passes the stack receiver and saves the next PC.
  * An exhausted, error-free tokenizer returns one.
  * An opcode above OP_16 returns zero. Any other opcode leads
    back to the call with the same receiver.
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

/-- The scanner calls Next with the address of its local tokenizer. -/
theorem callNext (ex : TextAccess p btcdRV64PushOnlyBase btcdRV64PushOnly.size)
    (mapped : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m) (arg : r 5 = sp + 16) :
    CheckedArrives p ⟨btcdRV64PushOnlyBase + 106, r, m⟩ (fun t =>
      t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64PushOnlyBase + 112 ∧
      t.regs 2 = r 2 ∧ t.regs 10 = sp + 16 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, arg, rfl, rfl⟩

private theorem linkRead (h : Access p sp g data bytes) : DataAccess p.readable sp 8 :=
  ⟨h.aligned, by simpa using h.read.field 0 8 (by decide)⟩

/-- When Next returns false the scanner restores its caller and
returns one when the error field is nil. -/
theorem returnTrue (h : Access p sp g data bytes)
    (mapped : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m) (stack : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra) (stop : r 10 = 0)
    (clean : readLE m (sp + 88) 8 = 0) :
    RunToRet (some p) ⟨btcdRV64PushOnlyBase + 112, r, m⟩
      (Returned sp ra (r 27) (fun out => out = m) true) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64PushOnlyBase btcdRV64PushOnly.size) :=
    Need.some.mpr h.scan
  rv_block mapped
  rw [stop, ite_eq_left (by decide)]
  rv_block mapped
  rw [stack, saved, even, clean]
  exact ⟨Spend.rvSlot h.read h.aligned (by decide) (by decide) (by decide),
    linkRead h, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The live opcode continues the scan through OP_16. Larger
opcodes restore the original caller and return zero. -/
theorem testOpcode (h : Access p sp g data bytes)
    (mapped : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m) (stack : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra) (yes : r 10 = 1)
    (op : UInt8) (ptr : readLE m (sp + 56) 8 = record btcdRV64OpcodesBase op)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (post : State → Prop)
    (reject : ¬ op.toNat ≤ 0x60 →
      ∀ t, Returned sp ra (r 27) (fun out => out = m) false t → post t)
    (accept : op.toNat ≤ 0x60 → ∀ cur : Nat → Word,
      cur 2 = sp → cur 5 = sp + 16 → cur 27 = r 27 →
      Returns p ⟨btcdRV64PushOnlyBase + 106, cur, m⟩ post) :
    RunToRet (some p) ⟨btcdRV64PushOnlyBase + 112, r, m⟩ post := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64PushOnlyBase btcdRV64PushOnly.size) :=
    Need.some.mpr h.scan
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
  by_cases le : op.toNat ≤ 0x60
  · rw [ite_eq_left (decide_eq_true le)]
    rv_block mapped 106
    exact accept le _ stack (by simp [put_apply, stack]) rfl
  · rw [ite_eq_right (mt of_decide_eq_true le)]
    rv_block mapped
    rw [stack, saved, even]
    exact ⟨linkRead h, reject le _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end BtcLean.Impl.ISA.RV64.PushOnly
