import BtcLean.Impl.ISA.X86.VerifyBackupNullSetup

/-!
  # A later empty x86-64 P2SH backup slot

  The loop reads both source pointers before clearing the next
  destination. Equal pointers bypass the allocator from this entry too.

  Checked claims:
  * An empty vector after the first reaches +1345 without a payload allocation.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags} {base fs : Word}

/-- The repeated loop entry clears the current destination of an empty
source and selects a null finish pointer. -/
theorem backupAgainNull (mapped : Mapped base verdictCode m)
    (read : UserSpan p.readable (r 3) 24) (out : UserSpan p.writable (r 13) 24)
    (first : readLE m (r 3) 8 = 0) (last : readLE m (r 3 + 8) 8 = 0)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1428, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1345 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 15 = r 15 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 12 = 0 ∧ t.regs 1 = 0 ∧
      t.mem = StackCopy.cleared m (r 13)) := by
  have src : UserSpan p.readable (r 3) 8 := by simpa using read.field 0 8 (by decide)
  have dst : UserSpan p.writable (r 13) 16 := by simpa using out.field 0 16 (by decide)
  have tail := Spend.xSlot (off := 16#64) (n := 8) out (by decide)
  x86_block mapped
  simp only [zeroAdd, addZero]
  refine ⟨Spend.xSlot read (by decide), src, tail, ?_⟩
  rw [first, last, BitVec.sub_self]
  have a := Eval.mapStore (v := 0) mapped ex tail
  x86_block a
  simp only [zeroAdd, addZero]
  refine ⟨dst, ?_⟩
  have head : UserSpan p.writable (r 13) 8 := by simpa using out.field 0 8 (by decide)
  have mid := Spend.xSlot (off := 8#64) (n := 8) out (by decide)
  have b := Eval.mapStore (v := 0) (Eval.mapStore (v := 0) a ex head) ex mid
  x86_block b
  x86_block b
  refine ⟨(ex.2 1345 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [StackCopy.cleared, BitVec.add_zero]
  rfl

end BtcLean.Impl.ISA.X86.Verify
