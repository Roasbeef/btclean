import BtcLean.Impl.ISA.X86.VerifyBackupMove
import BtcLean.Impl.ISA.X86.VerifyBackupByte

/-!
  # Advancing the x86-64 P2SH backup loop

  Both the inline store and the resolved bulk copy reach +1400.
  The finish pointer is written in the preceding slot after the
  code increments both vector cursors.

  Checked claims:
  * Only the current finish pointer changes.
  * Equality with the saved source end selects publication at +1637.
  * Otherwise the next allocation starts at +1428.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs dst stop : Word}

/-- The linked verifier writes the new finish, advances both cursors
and chooses the next allocation or publication from the saved end. -/
theorem backupAdvance (mapped : Mapped base verdictCode m)
    (access : UserSpan p.readable sp 2632) (bp : r 5 = sp + 2624)
    (dest : r 13 = dst) (mid : UserSpan p.writable (dst + 8#64) 8)
    (safe : DisjointRead (dst + 8#64) 8 (sp + 1904#64) 8)
    (saved : readLE m (sp + 1904#64) 8 = stop)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1400, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if stop = r 3 + 24 then 1637 else 1428) ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (dst + 8#64) (r 1 + r 12) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 15 = r 15 ∧
      t.regs 3 = r 3 + 24 ∧ t.regs 13 = dst + 24 ∧ t.regs 14 = r 14) := by
  x86_block mapped
  simp only [zeroAdd, dest, BitVec.reduceAdd, BitVec.reduceNeg]
  refine ⟨mid, ?_⟩
  have next := Eval.mapStore (v := r 1 + r 12) mapped ex mid
  x86_block next
  x86_frame bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [safe.read_store, saved]
  by_cases done : stop = r 3 + 24
  · rw [ite_eq_left (by simpa using done)]
    exact ⟨(ex.2 1637 (by decide +kernel)).1, _, .refl,
      by rw [ite_eq_left done]; rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simpa using done)]
  exact ⟨(ex.2 1428 (by decide +kernel)).1, _, .refl,
    by rw [ite_eq_right done]; rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify
