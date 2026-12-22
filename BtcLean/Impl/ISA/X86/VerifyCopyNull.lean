import BtcLean.Impl.ISA.X86.VerifyCopyPayload
import BtcLean.Impl.ISA.X86.VerifyBackupAdvance

/-!
  # The empty x86-64 P2SH backup slot

  Equal source pointers make the physical copy bypass the payload
  allocation. Only the destination vector's three pointers are cleared.

  Checked claims:
  * A null first vector reaches +1345 without a payload allocation.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs buf dst : Word} {n : Nat}

/-- The linked branch clears the first null source without any
payload call and selects a null finish pointer. -/
theorem copyNull (mapped : Mapped base verdictCode m)
    (access : UserSpan p.readable sp 2632) (bp : r 5 = sp + 2624)
    (more : readLE m (sp + 1904#64) 8 ≠ r 3)
    (read : UserSpan p.readable (r 3) 24) (out : UserSpan p.writable (r 0) 24)
    (first : readLE m (r 3) 8 = 0)
    (last : readLE m (r 3 + 8) 8 = 0)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1302, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1345 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      t.regs 5 = sp + 2624 ∧ t.regs 15 = r 15 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 0 ∧ t.regs 14 = r 0 ∧ t.regs 12 = 0 ∧ t.regs 1 = 0 ∧
      t.mem = StackCopy.cleared m (r 0)) := by
  have src : UserSpan p.readable (r 3) 8 := by simpa using read.field 0 8 (by decide)
  have dst : UserSpan p.writable (r 0) 16 := by simpa using out.field 0 16 (by decide)
  have tail := Spend.xSlot (off := 16#64) (n := 8) out (by decide)
  x86_block mapped
  x86_frame bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [ite_eq_right (by simpa using more)]
  x86_block mapped
  x86_block mapped
  simp only [zeroAdd, addZero]
  refine ⟨Spend.xSlot read (by decide), src, tail, ?_⟩
  rw [first, last, BitVec.sub_self]
  have a := Eval.mapStore (v := 0) mapped ex tail
  x86_block a
  simp only [zeroAdd, addZero]
  refine ⟨dst, ?_⟩
  have head : UserSpan p.writable (r 0) 8 := by simpa using out.field 0 8 (by decide)
  have mid := Spend.xSlot (off := 8#64) (n := 8) out (by decide)
  have b := Eval.mapStore (v := 0) (Eval.mapStore (v := 0) a ex head) ex mid
  x86_block b
  x86_block b
  refine ⟨(ex.2 1345 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    bp, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [StackCopy.cleared, BitVec.add_zero]
  rfl

end BtcLean.Impl.ISA.X86.Verify
