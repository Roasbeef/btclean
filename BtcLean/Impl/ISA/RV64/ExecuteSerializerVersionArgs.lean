import BtcLean.Impl.ISA.RV64.ExecuteSerializerVersionStart

/-!
  # The RV64 body checks capacity and saves all operands

  Checked claims:
  * Capacity eight admits the version store.
  * Both selectors are four bytes and both slice counts remain eight.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- Save the full transaction arguments after checking scratch capacity. -/
def versionArgs (m : Memory) (sp tx table receiver ptr : Word) : Memory :=
  let m := storeLE 8 m (sp + 120) tx
  let m := storeLE 4 m (sp + 144) 0
  let m := storeLE 4 m (sp + 148) 1
  let m := storeLE 8 m (sp + 160) 8
  let m := storeLE 8 m (sp + 168) 8
  let m := storeLE 8 m (sp + 152) ptr
  let m := storeLE 8 m (sp + 136) receiver
  storeLE 8 m (sp + 128) table

/-- All eight spills are contained in the same 176-byte area. -/
theorem versionArgs_frame (tx table receiver ptr : Word) :
    Scan.Framed m (versionArgs m sp tx table receiver ptr) sp 176 := by
  unfold versionArgs
  iterate 8 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The actual eight-byte capacity passes the four-byte bound.
The body saves the receiver, writer, encoding fields and scratch slice. -/
theorem serializerVersionArgs
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (safe : DisjointRead sp 176 btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (write : Span p.writable sp 176) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (protocol : r 13 = 0) (encoding : r 14 = 1)
    (length : r 16 = 8) (capacity : r 17 = 8) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 66, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBodyBase + 88 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 15 = r 15 ∧ t.regs 17 = 8 ∧
      t.mem = versionArgs m sp (r 10) (r 11) (r 12) (r 15)) := by
  rv_block mapped
  simp only [capacity, BitVec.reduceAdd]
  erw [ite_eq_right (by decide)]
  rv_block mapped
  simp only [top, BitVec.reduceAdd, store64]
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro tx
  rv_block tx
  simp only [top, protocol, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have first := tx.afterStore 4 0 (safe.storeField 144 4 (by decide))
  rv_block first
  simp only [top, encoding, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := first.afterStore 4 1 (safe.storeField 148 4 (by decide))
  iterate 5
    rv_block saved
    simp only [top, BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  simp only [length, capacity]
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, capacity, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
