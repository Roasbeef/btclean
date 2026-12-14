import BtcLean.Impl.ISA.RV64.ExecuteHashCall

/-!
  # The linked RV64 OP_EQUALVERIFY dispatch branch

  Checked claims:
  * The dispatcher's comparisons select opcodeEqualVerify for
    the live byte 136 and pass all five original arguments.
  * The checked call sets the dispatcher link to +1632.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra : Word} {s : State}


private theorem enterEqual (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 1616, r, m⟩
      (HandlerArguments btcdRV64OpcodeEqualVerifyBase (btcdRV64DispatchOpcodeBase + 1632) r m) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lowerEqual (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (byte : r 6 = 136) (limit : r 7 = 136) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 1596, r, m⟩
      (HandlerArguments btcdRV64OpcodeEqualVerifyBase (btcdRV64DispatchOpcodeBase + 1632) r m) := by
  iterate 2
    rv_block mapped
    rw [byte, ite_eq_right (by decide)]
  rv_block mapped
  rw [byte, limit, ite_eq_right (by decide)]
  apply enterEqual mapped ex

private theorem middleEqual (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (byte : r 6 = 136) (limit : r 7 = 136) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 1086, r, m⟩
      (HandlerArguments btcdRV64OpcodeEqualVerifyBase (btcdRV64DispatchOpcodeBase + 1632) r m) := by
  iterate 3
    rv_block mapped
    rw [byte, ite_eq_left (by decide)]
  apply lowerEqual mapped ex _ _
  · exact byte
  · exact limit

/-- The opcode byte selects the equality and verification handler.
The Go receiver moves to x14 after the record and data slice. -/
theorem selectEqual (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 136) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 48, r, m⟩
      (HandlerArguments btcdRV64OpcodeEqualVerifyBase (btcdRV64DispatchOpcodeBase + 1632) r m) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte, ite_eq_right (by decide)]
  rv_block mapped
  apply middleEqual mapped ex _ _
  · rfl
  · rfl

end BtcLean.Impl.ISA.RV64.Execute
