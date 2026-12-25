import BtcLean.Impl.ISA.RV64.ExecuteSigLeave
import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.HandlerImages

/-!
  # The dispatcher at OP_1 on RV64

  The locking script of a Taproot output starts with OP_1. The dispatcher has no
  function for it and calls PushInt with the number one. The opcode is not
  charged.

  Checked claims:
  * The opcode byte 81 selects the call of PushInt with the main stack and one.
  * After the call the dispatcher returns a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra : Word}

/-- The opcode byte selects the call of PushInt. -/
theorem selectOne (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 81)
    (engine : DataAccess p.readable (r 10) 1) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase ∧ t.regs 1 = btcdRV64DispatchOpcodeBase + 482 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 + 288 ∧ t.regs 11 = 1 ∧
      t.mem = m) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte, ite_eq_right (by decide)]
  iterate 6 rv_block mapped
  exact ⟨engine, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After the call the dispatcher sets a nil error. -/
theorem nilResult (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 482, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 486 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.mem = m) := by
  rv_until mapped ex 486
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The dispatcher then returns to its caller. -/
theorem leaveNil (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64DispatchOpcodeBase + 486, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 104 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
