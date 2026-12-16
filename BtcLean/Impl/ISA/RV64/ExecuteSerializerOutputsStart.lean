import BtcLean.Impl.ISA.RV64.ExecuteSerializerOutputCount

/-!
  # Initializing the RV64 base output loop

  Checked claims:
  * The nil count result selects the output path.
  * The live slice supplies the pointer, saved count and initial zero cursor.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- A successful count write loads the effective output slice, saves its length
and jumps to the first iteration with an empty prefix. -/
theorem serializerOutputsStart
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (read : Span p.readable sp 176) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (safe : DisjointRead sp 176 btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (write : Span p.writable sp 176)
    (ok : r 10 = 0)
    (table : DataAccess p.readable (readLE m (sp + 120) 8 + 32) 8)
    (len : DataAccess p.readable (readLE m (sp + 120) 8 + 40) 8) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 384, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBodyBase + 430 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = readLE m (sp + 120) 8 ∧ t.regs 7 = readLE m (readLE m (sp + 120) 8 + 40) 8 ∧
      t.regs 6 = readLE m (readLE m (sp + 120) 8 + 32) 8 ∧ t.regs 8 = 0 ∧
      t.mem = storeLE 8 m (sp + 88) (readLE m (readLE m (sp + 120) 8 + 40) 8)) := by
  rv_block mapped
  rw [ok, ite_eq_right (by decide)]
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), table, len, ?_, ?_⟩
  · exact Spend.rvSlot write aligned (by decide) (by decide) (by decide)
  have stored := mapped.afterStore 8 (readLE m (readLE m (sp + 120) 8 + 40) 8)
    (safe.storeField 88 8 (by decide))
  rv_block stored
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
