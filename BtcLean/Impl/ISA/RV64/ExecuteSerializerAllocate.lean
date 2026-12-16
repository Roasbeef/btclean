import BtcLean.Impl.ISA.RV64.ExecuteByteJump
import BtcLean.Impl.ISA.RV64.ExecuteSerializerReceive

/-!
  # The linked RV64 byte allocation after an empty receive

  Checked claims:
  * The zero receive flag selects the fallback allocation.
  * The real argument words use the byte descriptor and length and capacity eight.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The encoder only requests the fixed buffer after a failed receive.
The dynamic link and element size come from the mapped code and data. -/
theorem serializerAllocate {live : Word → Prop} {old : Word}
    (mapped : Mapped btcdRV64TxEncodeBase btcdRV64TxEncode m)
    (ex : TextAccess p btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
      (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size))
    (miss : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64TxEncodeBase + 92, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceBase ∧ t.regs 1 = btcdRV64TxEncodeBase + 124 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ByteTypeBase ∧
      t.regs 11 = 8 ∧ t.regs 12 = 8 ∧ t.mem = m ∧ readLE t.mem (t.regs 10) 8 = 1) := by
  have jump := support.jump.1
  have jumpEx := support.jump.2.1
  have stride := Text.readText (by decide +kernel) elem.1 0 8 (by decide +kernel)
  rw [BitVec.add_zero] at stride
  have one : readLE m btcdRV64ByteTypeBase 8 = 1 := by rw [stride]; decide +kernel
  rv_block mapped
  rw [miss, ite_eq_left (by decide)]
  rv_block mapped
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, one⟩

end BtcLean.Impl.ISA.RV64.Execute
