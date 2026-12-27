import BtcLean.Impl.ISA.RV64.ExecuteSerializerVersionBytes

/-!
  # The indirect SHA writer call for the transaction version

  Checked claims:
  * The four byte stores retain all 32 source bits.
  * The receiver, scratch slice and +136 continuation follow from the measured call.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The four stores in the scratch slice encode exactly the original low word. -/
theorem versionBytes_read (m : Memory) (ptr : Word) (v : BitVec 32) :
    (readLE (versionBytes m ptr v) ptr 4).truncate 32 = v := by
  have off (a b : Word) : ptr + a - (ptr + b) = a - b := by
    rw [← BitVec.sub_sub, BitVec.add_comm ptr, BitVec.add_sub_cancel]
  have start (a : Word) : ptr + a - ptr = a := by
    rw [BitVec.add_comm ptr, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [versionBytes, readLE, storeLE, off, start, ↓reduceIte]
  bv_decide

/-- The code reads the live writer method and calls it with the
receiver, the first four bytes of the slice and its original capacity. -/
theorem serializerVersionCall {entry : Word}
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (read : DataAccess p.readable (r 11 + 24) 8)
    (method : readLE m (r 11 + 24) 8 = entry)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 120, r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = btcdRV64TxEncodeBodyBase + 136 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = entry ∧
      t.regs 10 = r 12 ∧ t.regs 11 = r 15 ∧ t.regs 12 = 4 ∧
      t.regs 13 = r 17 ∧ t.mem = m) := by
  rv_block mapped
  simp only [method, BitVec.reduceAdd, site]
  exact ⟨read, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
