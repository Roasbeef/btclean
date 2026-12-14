import BtcLean.Impl.ISA.RV64.ExecuteHashCall

/-!
  # The linked RV64 OP_CHECKSIG dispatch branch

  Checked claims:
  * The dispatcher's comparisons select opcodeCheckSig for
    the live byte 172 and pass all five original arguments.
  * The checked call sets the dispatcher link to +2760.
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

private theorem enterCheckSig (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 2744, r, m⟩
      (HandlerArguments btcdRV64OpcodeCheckSigBase (btcdRV64DispatchOpcodeBase + 2760) r m) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem upperCheckSig (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (byte : r 6 = 172) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 2720, r, m⟩
      (HandlerArguments btcdRV64OpcodeCheckSigBase (btcdRV64DispatchOpcodeBase + 2760) r m) := by
  iterate 3
    rv_block mapped
    rw [byte, ite_eq_right (by decide)]
  apply enterCheckSig mapped ex

/-- The opcode byte selects the linked signature handler.
The Go receiver moves to x14 after the record and data slice. -/
theorem selectCheckSig (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 172) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 48, r, m⟩
      (HandlerArguments btcdRV64OpcodeCheckSigBase (btcdRV64DispatchOpcodeBase + 2760) r m) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte, ite_eq_left (by decide)]
  iterate 2 rv_block mapped
  apply upperCheckSig mapped ex _
  rfl

end BtcLean.Impl.ISA.RV64.Execute
