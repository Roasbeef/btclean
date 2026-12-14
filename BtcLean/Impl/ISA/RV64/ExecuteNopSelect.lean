import BtcLean.Impl.ISA.RV64.ExecuteNop

/-!
  # The RV64 OP_NOP dispatcher branch

  The dispatcher selects the inline OP_NOP implementation from the
  live opcode table. Its final comparison skips the upgradeable
  opcodes without reading script flags.

  Checked claims:
  * The OP_NOP record selects the dispatcher's nil return.
  * The return restores the stack pointer and caller link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option Elab.async false
set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp vm main val ra : Word}

/-- The dispatcher reloads the OP_NOP byte and enters its comparison
against OP_16 with the memory and stack pointer unchanged. -/
theorem nopRange (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 97) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 438 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 97 ∧ t.regs 6 = 97 ∧ t.mem = m) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte]
  rw [ite_eq_right (by decide)]
  iterate 3 rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The OP_NOP byte selects the branch shared with upgradeable
no-op opcodes. -/
theorem nopTarget (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (byte : r 5 = 97) (copy : r 6 = 97) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 438, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 2940 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 97 ∧ t.regs 6 = 97 ∧ t.mem = m) := by
  rv_block mapped
  rw [copy, ite_eq_right (by decide)]
  rv_block mapped
  rw [copy, ite_eq_right (by decide)]
  rv_block mapped
  rw [copy, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, byte, copy, rfl⟩

/-- The OP_NOP byte selects the inline nil return and skips the
upgradeable opcode checks. -/
theorem nopPlain (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (byte : r 5 = 97) (copy : r 6 = 97) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 2940, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 3036 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = m) := by
  rv_block mapped
  rw [copy, ite_eq_right (by decide)]
  rv_block mapped
  rw [byte, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- The linked dispatch epilogue restores the opcode frame and
returns nil to the saved link. -/
theorem leaveNop (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64DispatchOpcodeBase + 3036, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 104 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
