import BtcLean.Impl.ISA.RV64.ExecuteWireVariableStart

/-!
  # The RV64 counted-byte length call

  Checked claims:
  * The actual length argument becomes the CompactSize value.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The length, writer, protocol and scratch arguments reach
WriteVarIntBuf with the return link to the payload test. -/
theorem variableLength
    (mapped : Mapped btcdRV64WriteVarBytesBufBase btcdRV64WriteVarBytesBuf m)
    (ex : TextAccess p btcdRV64WriteVarBytesBufBase btcdRV64WriteVarBytesBuf.size) :
    CheckedArrives p ⟨btcdRV64WriteVarBytesBufBase + 74, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteVarIntBufBase ∧ t.regs 1 = btcdRV64WriteVarBytesBufBase + 86 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 14 ∧ t.regs 14 = r 16 ∧ t.regs 15 = r 17 ∧
      t.regs 16 = r 8 ∧ t.mem = m) := by
  rv_block mapped
  exact ⟨_, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
