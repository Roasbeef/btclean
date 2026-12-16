import BtcLean.Impl.ISA.X86.ExecuteSigningSequenceWrite

/-!
  # Changing sequences under NONE and SINGLE

  Checked claims:
  * Both loops skip the selected index and otherwise clear its
    current sequence before incrementing once.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- Only the selected slot skips the four-byte zero write. Both
paths reach the checked increment with the same count and index. -/
theorem signingSequenceStep (short : Bool) {dst : Word}
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (top : r 4 = sp + 8) (active : (r 0).toInt < (r 1).toInt)
    (read : UserSpan p.readable sp 304)
    (fit : (r 0).toNat < (readLE m (sp + 88) 8).toNat)
    (slot : UserSpan p.readable (readLE m (sp + 80) 8 + 8 * r 0) 8)
    (row : readLE m (readLE m (sp + 80) 8 + 8 * r 0) 8 = dst)
    (write : UserSpan p.writable dst 96) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + (if short then 897 else 832),
      r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + (if short then 897 else 832) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.regs 0 = r 0 + 1 ∧ t.regs 1 = r 1 ∧
      t.mem = if r 0 = r 10 then m else storeLE 4 m (dst + 88) 0) := by
  obtain ⟨ok, a, path, pc, regs, seg, mem⟩ :=
    signingSequenceChoose (f := f) (fs := fs) short mapped ex active
  by_cases yes : r 0 = r 10
  · rw [ite_eq_left yes] at pc
    obtain ⟨_, t, step, last, fields⟩ := signingSequenceInc
      (r := r) (f := a.flags) (fs := fs) short mapped ex
    rw [← pc, ← regs, ← seg, ← mem] at step
    refine ⟨ok, t, path.trans step, last, ?_⟩
    simpa only [ite_eq_left yes] using fields
  rw [ite_eq_right yes] at pc
  obtain ⟨_, b, store, loc, sp1, bp1, g1, fs1, lo1, hi1, idx, ax, count, mb⟩ :=
    signingSequenceWrite (f := a.flags) (fs := fs) short mapped ex top read fit slot row write
  rw [← pc, ← regs, ← seg, ← mem] at store
  have img : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash b.mem := by
    rw [mb]
    exact mapped.afterStore 4 0 ((missesText write ex).storeField 88 4 (by decide))
  obtain ⟨_, c, jump, pos, rc, fc, mc⟩ :=
    signingSequenceJump (r := b.regs) (f := b.flags) (fs := b.fsBase) short img ex
  rw [← loc] at jump
  obtain ⟨_, t, inc, last, sp2, bp2, g2, fs2, lo2, hi2, j, x, n, mt⟩ :=
    signingSequenceInc (r := b.regs) (f := c.flags) (fs := b.fsBase) short img ex
  rw [← pos, ← rc, ← fc, ← mc] at inc
  refine ⟨ok, t, path.trans (store.trans (jump.trans inc)), last,
    sp2.trans sp1, bp2.trans bp1, g2.trans g1, fs2.trans fs1, lo2.trans lo1, hi2.trans hi1,
    j.trans idx, ?_, n.trans count, ?_⟩
  · rw [x, ax]
  rw [ite_eq_right yes]
  exact mt.trans mb

end BtcLean.Impl.ISA.X86.Execute
