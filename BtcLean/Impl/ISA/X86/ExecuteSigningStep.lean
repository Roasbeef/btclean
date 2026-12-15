import BtcLean.Impl.ISA.X86.ExecuteSigningSet

/-!
  # One signing input

  Checked claims:
  * The two measured guards lead to the same pointer for the current
    index, followed by exactly the selected script stores and increment.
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

/-- The count and index tests, indexed load and measured stores
replace exactly one header before the cursor advances. -/
theorem signingStep {dst : Word}
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (top : r 4 = sp + 8) (lo : r 46 = 0) (hi : r 47 = 0)
    (active : (r 0).toInt < (r 2).toInt) (read : UserSpan p.readable sp 304)
    (fit : (r 0).toNat < (readLE m (sp + 88) 8).toNat)
    (slot : UserSpan p.readable (readLE m (sp + 80) 8 + 8 * r 0) 8)
    (row : readLE m (readLE m (sp + 80) 8 + 8 * r 0) 8 = dst)
    (write : UserSpan p.writable dst 96) (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (clear : DisjointRead dst 96 btcdAMD64Barrier 4) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 300, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 300 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 + 1 ∧ t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧
      t.regs 8 = r 8 ∧ t.regs 9 = r 9 ∧ t.regs 10 = r 10 ∧
      t.mem = signingWrite m dst (if r 0 = r 10 then r 8 else 0)
        (if r 0 = r 10 then r 6 else 0) (if r 0 = r 10 then r 9 else 0)) := by
  let take := decide (r 0 = r 10)
  have pick : (if take then r 10 else r 0) = r 0 := by
    simp only [take, decide_eq_true_eq, ite_eq_right_iff]
    intro h
    exact h.symm
  obtain ⟨ok, a, path, pc, regs, seg, mem⟩ := signingChoose (f := f) (fs := fs) mapped ex active
  have head : a.pc = btcdAMD64CalcSignatureHashBase + (if take then 314 else 377) := by
    simpa only [take, decide_eq_true_eq] using pc
  obtain ⟨_, b, load, loc, sp1, bp1, g1, fs1, lo1, hi1, ax, dx, si, r8, r9, r10, rcx, mb⟩ :=
    signingRow (f := a.flags) (fs := fs) take mapped ex top read
      (by rw [pick]; exact fit) (by rw [pick]; exact slot)
  rw [← head, ← regs, ← seg, ← mem] at load
  rw [pick, row] at rcx
  obtain ⟨_, c, set, pos, sp2, bp2, g2, fs2, lo2, hi2, x, d, s, p8, p9, p10, mc⟩ :=
    signingSet (r := b.regs) (f := b.flags) (fs := b.fsBase) take mapped ex
      (lo1.trans lo) (hi1.trans hi) (by rw [rcx]; exact write)
      barrier disabled (by rw [rcx]; exact clear)
  rw [← loc, ← mb] at set
  rw [rcx, r8, si, r9] at mc
  have frame : Framed m c.mem (dst + 40) 24 := by rw [mc]; exact signingWrite_frame
  have img := frame.mapped ((missesText write ex).storeField 40 24 (by decide)) mapped
  obtain ⟨_, t, inc, last, sp3, bp3, g3, fs3, lo3, hi3, j, n, l, u, v, k, mt⟩ :=
    signingInc (r := c.regs) (f := c.flags) (fs := c.fsBase) img ex
  rw [← pos] at inc
  refine ⟨ok, t, path.trans (load.trans (set.trans inc)), last,
    sp3.trans (sp2.trans sp1), bp3.trans (bp2.trans bp1), g3.trans (g2.trans g1),
    fs3.trans (fs2.trans fs1), lo3.trans (lo2.trans lo1), hi3.trans (hi2.trans hi1),
    ?_, n.trans (d.trans dx), l.trans (s.trans si), u.trans (p8.trans r8),
    v.trans (p9.trans r9), k.trans (p10.trans r10), ?_⟩
  · rw [j, x, ax]
  simpa only [take, decide_eq_true_eq] using mt.trans mc

end BtcLean.Impl.ISA.X86.Execute
