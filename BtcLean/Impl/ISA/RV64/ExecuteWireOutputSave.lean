import BtcLean.Impl.ISA.RV64.ExecuteWireOutputStart

/-!
  # The remaining RV64 output writer arguments

  Checked claims:
  * The active row is touched only with read permission.
  * An eight-byte scratch buffer reaches the second group of stores.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The output writer saves its protocol, row, table, receiver and
scratch slice after checking the actual scratch length. -/
def outputSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 4 m (sp + 104) (r 12)
  let m := storeLE 8 m (sp + 112) (r 14)
  let m := storeLE 8 m (sp + 96) (r 11)
  let m := storeLE 8 m (sp + 88) (r 10)
  let m := storeLE 8 m (sp + 136) (r 17)
  let m := storeLE 8 m (sp + 128) (r 16)
  storeLE 8 m (sp + 120) (r 15)

/-- All argument stores fit above the link in the reserved stack. -/
theorem outputSpills_frame (r : Nat → Word) :
    Scan.Framed m (outputSpills m sp r) sp 144 := by
  unfold outputSpills
  iterate 7 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The actual byte touch and length check lead to the amount load
with all seven live parameters in their measured stack positions. -/
theorem outputSave
    (mapped : Mapped btcdRV64WriteTxOutBufBase btcdRV64WriteTxOutBuf m)
    (ex : TextAccess p btcdRV64WriteTxOutBufBase btcdRV64WriteTxOutBuf.size)
    (safe : DisjointRead sp 144 btcdRV64WriteTxOutBufBase btcdRV64WriteTxOutBuf.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (read : DataAccess p.readable (r 14) 1) (len : r 16 = 8) :
    CheckedArrives p ⟨btcdRV64WriteTxOutBufBase + 64, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteTxOutBufBase + 88 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 14 = r 14 ∧
      t.regs 15 = r 15 ∧ t.regs 16 = r 16 ∧ t.regs 17 = r 17 ∧
      t.mem = outputSpills m sp r) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [ite_eq_right (by rw [len]; decide)]
  rv_block mapped
  simp only [top, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 4 (r 12) (safe.storeField 104 4 (by decide))
  iterate 6
    rv_block saved
    simp only [top, BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  exact ⟨_, .refl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
