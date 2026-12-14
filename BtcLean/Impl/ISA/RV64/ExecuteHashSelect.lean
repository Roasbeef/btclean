import BtcLean.Impl.ISA.RV64.ExecuteDupOne

/-!
  # OP_HASH160 in the RV64 dispatcher

  The linked comparisons use the opcode byte in the actual
  record. The selected call permutes the Go arguments so that
  the receiver follows the opcode and data slice.

  Checked claims:
  * The comparison path for byte 169 calls opcodeHash160.
  * The handler receives the original opcode, slice and receiver.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}

/-- The dispatcher supplies the opcode first and the receiver last,
leaving the goroutine, stack pointer and memory intact. -/
def HashArguments (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = btcdRV64OpcodeHash160Base ∧ t.regs 1 = btcdRV64DispatchOpcodeBase + 2710 ∧
  t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 11 ∧ t.regs 11 = r 12 ∧
  t.regs 12 = r 13 ∧ t.regs 13 = r 14 ∧ t.regs 14 = r 10 ∧ t.mem = m

private theorem hashEnter (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 2694, r, m⟩ (HashArguments r m) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem highSelect (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (byte : r 6 = 169) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 2376, r, m⟩ (HashArguments r m) := by
  iterate 3
    rv_block mapped
    rw [byte, ite_eq_left (by decide)]
  apply hashEnter mapped ex

/-- The live record for OP_HASH160 selects the linked handler.
The saved link points immediately after the call. -/
theorem selectHash (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 169) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 48, r, m⟩ (HashArguments r m) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte, ite_eq_left (by decide)]
  iterate 2 rv_block mapped
  apply highSelect mapped ex _
  rfl

end BtcLean.Impl.ISA.RV64.Execute
