import BtcLean.Impl.ISA.RV64.ExecuteSerializerInputsCall

/-!
  # The RV64 base input writer frame

  Checked claims:
  * The guarded prologue saves the real link and argument words.
  * The incoming caller link remains in its own slot.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The base input writer saves x1 at offset zero and spills its live arguments. -/
def inputSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 4 m (sp + 104) (r 12)
  let m := storeLE 8 m (sp + 112) (r 14)
  let m := storeLE 8 m (sp + 136) (r 17)
  let m := storeLE 8 m (sp + 96) (r 11)
  let m := storeLE 8 m (sp + 88) (r 10)
  let m := storeLE 8 m (sp + 120) (r 15)
  let m := storeLE 8 m (sp + 128) (r 16)
  m

/-- The saved fields fit in the declared frame and spill area. -/
theorem inputSaved_frame (r : Nat → Word) :
    Scan.Framed m (inputSaved m sp r) sp 144 := by
  unfold inputSaved
  iterate 8 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The 80-byte frame saves x1 twice at the same address.
The caller's own link at offset 80 is outside all argument stores. -/
theorem inputStart
    (mapped : Mapped btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf m)
    (ex : TextAccess p btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf.size)
    (safe : DisjointRead sp 144 btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp + 80) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨btcdRV64WriteTxInBufBase, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteTxInBufBase + 72 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 16 = r 16 ∧ t.regs 17 = r 17 ∧
      t.mem = inputSaved m sp r) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 4 (r 12) (safe.storeField 104 4 (by decide))
  iterate 6
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  exact ⟨_, .refl, rfl, BitVec.add_zero _, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
