import BtcLean.Impl.ISA.RV64.ExecuteZeroSpend

/-!
  # RV64 dispatch of OP_1 through OP_16

  The dispatcher loads the byte from the live record. The call
  passes a pointer to the main stack and the positive number.

  Checked claims:
  * The sixteen opcodes reach PushInt with arguments vm + 288 and
    the opcode minus 80.
  * The dispatcher returns a nil error after PushInt.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp vm main val ra : Word}

/-- The live record for OP_1 through OP_16 leads to a linked PushInt
call on the main stack with the decoded small integer. -/
theorem selectPositive (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = val)
    (low : 80 < val.toNat) (high : val.toNat ≤ 96)
    (probe : DataAccess p.readable (r 10) 1) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase ∧ t.regs 1 = btcdRV64DispatchOpcodeBase + 482 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 + 288 ∧
      t.regs 11 = val - 80 ∧ t.mem = m) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte]
  iterate 3
    rw [ite_eq_right (by
      intro cond
      have h := of_decide_eq_true cond
      simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceToNat] at h
      omega)]
    rv_block mapped
  rw [ite_eq_left (by exact decide_eq_true low)]
  rv_block mapped
  rw [ite_eq_right (by
    intro cond
    have h := of_decide_eq_true cond
    simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceToNat] at h
    omega)]
  rv_block mapped
  rw [ite_eq_left (by exact decide_eq_true high)]
  rv_block mapped
  refine ⟨probe, _, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  change val + (-80) &&& 255 = val - 80
  have a : 80 < val := low
  have b : val ≤ 96 := high
  clear * - a b
  bv_decide

/-- After the PushInt return, dispatchOpcode restores its caller
and returns a nil error. -/
theorem leavePositive (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64DispatchOpcodeBase + 482, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 104 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
