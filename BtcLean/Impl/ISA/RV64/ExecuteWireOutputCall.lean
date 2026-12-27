import BtcLean.Impl.ISA.RV64.ExecuteWireOutputStore

/-!
  # The actual RV64 output amount call

  Checked claims:
  * The loaded writer method receives the entire buffer with a +168 link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The writer call uses the two live interface registers and
the full scratch slice that now holds the amount bytes. -/
theorem outputAmountCall {entry : Word}
    (mapped : Mapped btcdRV64WriteTxOutBufBase btcdRV64WriteTxOutBuf m)
    (ex : TextAccess p btcdRV64WriteTxOutBufBase btcdRV64WriteTxOutBuf.size)
    (slot : DataAccess p.readable (r 10 + 24) 8)
    (target : readLE m (r 10 + 24) 8 = entry)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64WriteTxOutBufBase + 152, r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = btcdRV64WriteTxOutBufBase + 168 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = entry ∧
      t.regs 10 = r 11 ∧ t.regs 11 = r 15 ∧ t.regs 12 = r 16 ∧
      t.regs 13 = r 17 ∧ t.mem = m) := by
  rv_block mapped
  simp only [target, BitVec.reduceAdd, site]
  exact ⟨slot, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
