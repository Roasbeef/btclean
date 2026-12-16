import BtcLean.Impl.ISA.RV64.ExecuteSerializerVersionCall

/-!
  # The RV64 CompactSize writer frame

  Checked claims:
  * Its 40-byte frame and three caller spills retain the original call link.
  * The actual guard admits the frame without growth.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The writer saves its return address below the caller and
spills the interface and scratch pointer above the caller link. -/
def compactSaved (m : Memory) (sp link table receiver ptr : Word) : Memory :=
  let m := storeLE 8 m (sp + 0) link
  let m := storeLE 8 m (sp + 48) table
  let m := storeLE 8 m (sp + 56) receiver
  storeLE 8 m (sp + 80) ptr

/-- The four stores are confined to the frame and spill words. -/
theorem compactSaved_frame (link table receiver ptr : Word) :
    Scan.Framed m (compactSaved m sp link table receiver ptr) sp 88 := by
  unfold compactSaved
  iterate 4 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The caller's own link at offset 40 lies between the saved return
and spill area. Both return addresses remain available. -/
theorem compactSaved_links (m : Memory) (sp link table receiver ptr : Word) :
    let out := compactSaved m sp link table receiver ptr
    readLE out (sp + 0) 8 = link ∧ readLE out (sp + 40) 8 = readLE m (sp + 40) 8 := by
  dsimp only [compactSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

/-- The no-growth path performs both saves at the same address
and reaches the first unsigned length test with the same arguments. -/
theorem compactStart
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (safe : DisjointRead sp 88 btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (write : Span p.writable sp 88) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp + 40) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteVarIntBufBase + 62 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 16 = r 16 ∧
      t.mem = compactSaved m sp (r 1) (r 10) (r 11) (r 14)) := by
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
  iterate 3
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  exact ⟨_, .refl, rfl, BitVec.add_zero _, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
