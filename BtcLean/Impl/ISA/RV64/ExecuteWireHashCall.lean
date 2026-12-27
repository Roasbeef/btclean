import BtcLean.Impl.ISA.RV64.ExecuteWireOutpointCall

/-!
  # The RV64 writer call for the previous transaction hash

  Checked claims:
  * The callee reads the first byte and reloads the method from the actual table.
  * The writer gets exactly the initial 32 bytes of this input record.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The call through the live interface carries the digest receiver and
the outpoint's transaction ID as a slice of length and capacity 32. -/
theorem outpointHash {entry : Word}
    (mapped : Mapped btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf m)
    (ex : TextAccess p btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf.size)
    (read : DataAccess p.readable (r 14) 1)
    (slot : DataAccess p.readable (r 10 + 24) 8)
    (method : readLE m (r 10 + 24) 8 = entry)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64WriteOutPointBufBase + 70, r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = btcdRV64WriteOutPointBufBase + 92 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = entry ∧
      t.regs 10 = r 11 ∧ t.regs 11 = r 14 ∧ t.regs 12 = 32 ∧ t.regs 13 = 32 ∧
      t.mem = m) := by
  rv_block mapped
  simp only [ method, BitVec.reduceAdd, site]
  exact ⟨read, slot, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
