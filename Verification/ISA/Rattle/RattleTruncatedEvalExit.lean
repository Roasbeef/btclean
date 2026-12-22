import RattleVerifyRetire
import BtcLean.Impl.ISA.X86.EvalTruncated

/-!
  # Core EvalScript's protected return

  The guard in the interpreter frame matches the thread word. The
  fall-through restores the six saved registers and returns the low
  32 bits of R14 to the VerifyScript caller.

  Checked claims:
  * Twelve processor cycles include the thread-relative load,
    both sides of the guard comparison and the checked RET.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

set_option maxRecDepth 65536

variable {p : RV64.Permissions} {base fs sp ret : Word} {m : Memory}
  {regs r : Nat → Word} {f : Flags}

private theorem eval_pops (mapped : Mapped base Eval.body m)
    (access : UserSpan p.readable sp 1848) (aligned : sp.toNat % 8 = 0)
    (stack : r 4 = sp + 1848) (kept : Eval.Retained p m sp fs ret r)
    (bp : regs 5 = sp + 1840) (ex : UserSpan p.executable base Eval.body.size) :
    ReturnSegment p ⟨base + 1457, regs, f, m, fs⟩ (fun k t =>
      k = 9 ∧ t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧
      t.regs 0 = ((regs 14).truncate 32).zeroExtend 64 ∧ t.mem = m) := by
  obtain ⟨s5, s15, s14, s13, s12, s3, _, _, link, slot, valid⟩ := kept
  rattle_return mapped
  simp only [bp, VectorFrame.zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  iterate 6 refine ⟨Spend.xSlot access (by decide), frame_slot aligned (by decide), ?_⟩
  refine ⟨link, frame_slot aligned (by decide), ?_⟩
  rw [slot]
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte,
    s3, s5, s12, s13, s14, s15, stack, BitVec.add_assoc, BitVec.reduceAdd, and_true]
  exact valid

/-- The matching saved and thread guards select the normal twelve-cycle
return. RAX receives the low word of the verdict in R14, the stack and
saved registers return to the caller, and memory is unchanged. -/
theorem eval_retire (mapped : Mapped base Eval.body m)
    (access : UserSpan p.readable sp 1848) (aligned : sp.toNat % 8 = 0)
    (tlsAligned : (fs + 40).toNat % 8 = 0) (stack : r 4 = sp + 1848)
    (kept : Eval.Retained p m sp fs ret r) (bp : regs 5 = sp + 1840)
    (ex : UserSpan p.executable base Eval.body.size) :
    ThreadReturn p ⟨base + 1438, regs, f, m, fs⟩ (fun k t =>
      k = 12 ∧ t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧
      t.regs 0 = ((regs 14).truncate 32).zeroExtend 64 ∧ t.mem = m) := by
  obtain ⟨tls, copy, _⟩ := kept.2.2.2.2.2.2
  let canary := readLE m (fs + 40#64) 8
  change readLE m (sp + 1784#64) 8 = canary at copy
  let load := put regs 0 canary
  let diff := put load 0 0
  let cmp : Flags := .compare true canary canary
  refine ThreadReturn.row (off := 1438) (n := 4)
    (op := .mov true (.reg 0) (.mem false (some 5) none 0 (-56)))
    (t := ⟨base + 1442, load, f, m, fs⟩) mapped ex (by decide +kernel) ?_ ?_ ?_ ?_
  · simpa [Allowed, Operand.permitted, addressOf, bp, BitVec.add_assoc] using
      Spend.xSlot (off := 1784#64) (n := 8) access (by decide)
  · simp [Aligned, AlignedOperand, addressOf, bp, BitVec.add_assoc]
    omega
  · simp [execute, source, write, resize, addressOf, bp, BitVec.add_assoc, copy, load]
  refine ThreadReturn.row (off := 1442) (n := 9)
    (op := .sub true (.reg 0) (fsOperand 40))
    (t := ⟨base + 1451, diff, cmp, m, fs⟩) mapped ex (by decide +kernel) ?_ ?_ ?_ ?_
  · simpa [Allowed, Operand.permitted, Operand.modify, fsOperand, addressOf] using tls
  · simpa [Aligned, AlignedOperand, fsOperand, addressOf] using tlsAligned
  · simp [execute, fsOperand, source, write, resize, addressOf, canary,
      BitVec.add_assoc, load, cmp, diff, put_apply]
  refine ThreadReturn.row (off := 1451) (n := 6) (op := .jcc 5 11446)
    (t := ⟨base + 1457, diff, cmp, m, fs⟩) mapped ex (by decide +kernel)
    trivial trivial ?_ ?_
  · simp [execute, cmp, Flags.test, Flags.zero, resize, BitVec.add_assoc]
  have keep : diff 5 = sp + 1840 := by simp [diff, load, put_apply, bp]
  have result : diff 14 = regs 14 := by simp [diff, load, put_apply]
  rw [← result]
  obtain ⟨pc, _, t, path, run, rfl, done⟩ :=
    (eval_pops (f := cmp) mapped access aligned stack kept keep ex).thread
  exact ⟨pc, 9, t, path, run, rfl, done⟩

#assert_axioms eval_retire

end BtcLean.Impl.ISA.X86.Rattle
