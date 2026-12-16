import BtcLean.Impl.ISA.RV64.ExecuteSerializerDefer

/-!
  # The linked RV64 transaction-body invocation

  Checked claims:
  * The protocol and encoding words have exactly four source bytes.
  * The body call restores the five original arguments and passes the full scratch slice.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- An unsigned four-byte read is exactly its low word zero-extended. -/
theorem serializerWord (m : Memory) (a : Word) :
    readLE m a 4 = ((readLE m a 4).truncate 32).zeroExtend 64 := by
  simp only [readLE]
  bv_decide

/-- The encoder reloads the five inputs and forwards the three live
scratch registers. The measured call links back to +202. -/
theorem serializerBody
    (mapped : Mapped btcdRV64TxEncodeBase btcdRV64TxEncode m)
    (ex : TextAccess p btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (read : Span p.readable sp 200) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64TxEncodeBase + 180, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBodyBase ∧ t.regs 1 = btcdRV64TxEncodeBase + 202 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (sp + 168) 8 ∧
      t.regs 11 = readLE m (sp + 176) 8 ∧ t.regs 12 = readLE m (sp + 184) 8 ∧
      t.regs 13 = readLE m (sp + 192) 4 ∧ t.regs 14 = readLE m (sp + 196) 4 ∧
      t.regs 15 = r 5 ∧ t.regs 16 = r 16 ∧ t.regs 17 = r 6 ∧ t.mem = m) := by
  rv_block mapped
  rw [top]
  refine ⟨?_, ?_, ?_, ?_, ?_, _, .refl, rfl, rfl, top, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Execute
