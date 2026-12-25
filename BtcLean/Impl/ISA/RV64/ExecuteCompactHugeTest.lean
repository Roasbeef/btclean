import BtcLean.Impl.ISA.RV64.ExecuteCompactPrepare

/-!
  # The RV64 nine-byte CompactSize selection

  WriteVarIntBuf writes a count of 2^32 or more with two calls. It saves its
  arguments for the time after the first call.

  Checked claims:
  * All three thresholds are checked against the measured count.
  * The six arguments are saved in the frame and in the spill slots.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

/-- The arguments that the routine needs after the first call. -/
def compactSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 72) (r 13)
  let m := storeLE 8 m (sp + 88) (r 15)
  let m := storeLE 8 m (sp + 80) (r 14)
  let m := storeLE 8 m (sp + 56) (r 11)
  let m := storeLE 8 m (sp + 48) (r 10)
  storeLE 8 m (sp + 96) (r 16)

/-- A count of 2^32 or more reaches the marker store with all arguments
saved. -/
theorem compactHugeTest
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (safe : DisjointRead sp 104 btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (write : Span p.writable sp 104) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (lo : 2 ^ 32 ≤ (r 13).toNat) (len : r 15 = 8) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase + 62, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteVarIntBufBase + 278 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 14 = r 14 ∧ t.regs 16 = r 16 ∧
      t.mem = compactSpills m sp r) := by
  rv_block mapped
  rw [ite_eq_left (by simp; omega)]
  rv_block mapped
  rw [ite_eq_left (by simp; omega)]
  rv_block mapped
  rw [ite_eq_left (by simp; omega)]
  rv_block mapped
  rw [ite_eq_right (by rw [len]; decide)]
  rv_block mapped
  simp only [top, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 13) (safe.storeField 72 8 (by decide))
  iterate 5
    rv_block saved
    simp only [top, BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  exact ⟨_, .refl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
