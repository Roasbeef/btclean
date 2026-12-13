import BtcLean.Impl.ISA.RV64.EvalLoop
import BtcLean.Impl.ISA.RV64.GetOp

/-!
  # Cleanup and return from the empty RV64 interpreter

  Both work vectors have null backing pointers. Cleanup therefore
  goes directly to the canary and restores the caller from the upper
  end of the interpreter frame.

  Checked claims:
  * Cleanup reads the original canary and saved register values.
  * The final compressed return retires with a true result in a0.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary : Word}

private theorem upper (out : Outputs p sp r) (frame : Framed (result r m) heap sp 1624)
    (off : Word) (lo : 1624 ≤ off.toNat) (hi : off.toNat + 8 ≤ 1744) :
    readLE heap (sp + off) 8 = readLE m (sp + off) 8 := by
  rw [frame]
  · apply result_read
    obtain ⟨pos, init, err⟩ := out
    refine ⟨?_, ?_, fun h => ?_⟩
    · simpa using pos.2.field off.toNat 8 hi
    · simpa using init.2.field off.toNat 8 hi
    · simpa using (err h).2.field off.toNat 8 hi
  · intro i h
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The guard indirection and guard word survive the stack and output writes. -/
def Canary (p : Permissions) (m : Memory) (base sp guard canary : Word)
    (r : Nat → Word) : Prop :=
  DataAccess p.readable (base + 0x6bba48#64) 8 ∧
  readLE m (base + 0x6bba48#64) 8 = guard ∧
  DisjointRead sp 1744 (base + 0x6bba48#64) 8 ∧ Outside r (base + 0x6bba48#64) 8 ∧
  DataAccess p.readable guard 8 ∧ readLE m guard 8 = canary ∧
  DisjointRead sp 1744 guard 8 ∧ Outside r guard 8

private theorem afterOutput {a : Word} (frame : Framed (result r m) heap sp 1624)
    (safe : DisjointRead sp 1744 a 8) (out : Outside r a 8) :
    readLE heap a 8 = readLE m a 8 := by
  rw [frame, result_read m out]
  exact fun i hi => le_trans (by decide : 1624 ≤ 1744) (safe i hi)

set_option maxHeartbeats 1900000 in
-- Decode the guard comparison and thirteen restores through the actual return.
/-- The empty vectors need no deallocation. The interpreter checks
the saved guard and returns success to its original caller. -/
theorem cleanup (mapped : Text.Mapped base body heap)
    (access : Span p.readable sp 1744) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 1744) (link : r 1 &&& ~~~1 = r 1)
    (check : Canary p m base sp guard canary r)
    (saved : Saved m sp canary r) (out : Outputs p sp r)
    (done : Exit base sp r m ⟨base + 538, regs, heap⟩)
    (ex : TextAccess p base body.size) :
    Returns p ⟨base + 538, regs, heap⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ t.mem = heap) := by
  obtain ⟨_, top, gp, tp, yes, cur, last, empty, frame⟩ := done
  dsimp only at top gp tp yes cur last empty frame
  obtain ⟨cell, ptr, safe, apart, valid, value, outside, sep⟩ := check
  obtain ⟨ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, copy, _⟩ := saved
  change RunToRetC (some p) _ _
  have exec : Need (some p) (fun p => TextAccess p base body.size) := Need.some.mpr ex
  rv_block mapped
  rw [cur, last, ite_eq_left (by decide)]
  rv_block mapped
  rw [last, ite_eq_left (by decide)]
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [empty, ite_eq_left (by decide)]
  rv_block mapped
  simp only [top, BitVec.reduceAdd]
  refine ⟨cell, Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [afterOutput frame safe apart, ptr]
  refine ⟨valid, ?_⟩
  rw [afterOutput frame outside sep, value, upper out frame _ (by decide) (by decide)]
  erw [copy, BitVec.xor_self, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, yes]
  iterate 13 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  simp (config := { decide := true }) (disch := decide) only [GetOp.Restored, put_apply,
    ↓reduceIte, upper out frame, gp, tp, stack, true_and]
  have dest : readLE m (sp + 1736) 8 &&& ~~~1 = r 1 := by
    erw [ra]
    exact link
  exact ⟨dest,
    ⟨ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.Eval
