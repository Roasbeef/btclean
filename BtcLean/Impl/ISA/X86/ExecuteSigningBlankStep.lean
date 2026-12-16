import BtcLean.Impl.ISA.X86.ExecuteSigningBlankRow

/-!
  # One SINGLE blank output

  Checked claims:
  * The two guarded reads select the same record through the
    amount write. The three script writes complete the blank row.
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

/-- Both measured reads select the same output, including after
the amount write. The cleared script precedes the checked increment. -/
theorem signingBlankStep {dst : Word}
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (read : UserSpan p.readable sp 304) (top : r 4 = sp + 8)
    (lo : r 46 = 0) (hi : r 47 = 0) (active : (r 0).toInt < (r 10).toInt)
    (fit : (r 0).toNat < (readLE m (sp + 112) 8).toNat)
    (slot : UserSpan p.readable (readLE m (sp + 104) 8 + 8 * r 0) 8)
    (row : readLE m (readLE m (sp + 104) 8 + 8 * r 0) 8 = dst)
    (write : UserSpan p.writable dst 32)
    (stack : DisjointRead dst 32 sp 304)
    (table : DisjointRead dst 32 (readLE m (sp + 104) 8 + 8 * r 0) 8)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (clear : DisjointRead dst 32 btcdAMD64Barrier 4) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 736, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 736 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.regs 0 = r 0 + 1 ∧
      t.mem = blankRow m dst) := by
  obtain ⟨ok, a, path, pc, sp1, bp1, g1, fs1, lo1, hi1, idx, ax, ma⟩ :=
    signingBlankAmount (f := f) (fs := fs) mapped ex read top active fit slot row write
  have frame : Framed m a.mem dst 32 := by
    intro x k gap
    have first := gap.storeField 0 8 (by decide)
    rw [BitVec.add_zero] at first
    rw [ma, first.read_store]
  have img := frame.mapped (missesText write ex) mapped
  have addr : readLE a.mem (sp + 104) 8 + 8 * a.regs 0 =
      readLE m (sp + 104) 8 + 8 * r 0 := by
    erw [frame _ _ (stack.field 104 8 (by decide)), ax]
    rfl
  obtain ⟨_, b, load, loc, sp2, bp2, g2, fs2, lo2, hi2, j, bx, dst', mb⟩ :=
    signingBlankRow (f := a.flags) (fs := a.fsBase) img ex (sp1.trans top) read
      (by erw [ax, frame _ _ (stack.field 112 8 (by decide))]; exact fit)
      (by rw [addr]; exact slot)
  rw [← pc] at load
  rw [addr, frame _ _ table, row] at dst'
  obtain ⟨_, t, set, pos, sp3, bp3, g3, fs3, lo3, hi3, k, cx, mc⟩ :=
    signingBlankScript (f := b.flags) (fs := b.fsBase) img ex
      (lo2.trans (lo1.trans lo)) (hi2.trans (hi1.trans hi))
      (by rw [dst']; exact write) barrier ((frame _ _ clear).trans disabled)
      (by rw [dst']; exact clear)
  rw [← loc, ← mb] at set
  refine ⟨ok, t, path.trans (load.trans set), pos, sp3.trans (sp2.trans sp1),
    bp3.trans (bp2.trans bp1), g3.trans (g2.trans g1), fs3.trans (fs2.trans fs1),
    lo3.trans (lo2.trans lo1), hi3.trans (hi2.trans hi1), k.trans (j.trans idx), ?_, ?_⟩
  · rw [cx, bx, ax]
  rw [mc, ma, dst']
  rfl

end BtcLean.Impl.ISA.X86.Execute
