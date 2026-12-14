import BtcLean.Impl.ISA.RV64.ExecuteEqualLoop

/-!
  # The twenty-byte comparison in btcd's linked RV64 runtime

  Checked claims:
  * The selected twenty-byte slices use the linked four-byte loop.
  * The checked return reports one exactly for matching byte ranges
    and zero otherwise. All memory stays unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra : Word} {s : State}


variable {a b : Word}

private theorem beginEqual (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (ptrs : r 10 ≠ r 11) (len : r 12 = 20) :
    CheckedArrives p ⟨btcdRV64MemEqualBase, r, m⟩ (fun t =>
      t.pc = btcdRV64MemEqualBase + 270 ∧ t.regs 1 = r 1 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = 20 ∧ t.regs 23 = 4) := by
  rv_block mapped
  rw [ite_eq_left (bne_iff_ne.mpr ptrs)]
  rv_block mapped
  rw [len, ite_eq_right (by decide)]
  rv_block mapped
  rw [len, ite_eq_left (by decide)]
  rv_block mapped
  rw [len, ite_eq_right (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, len, rfl⟩

private theorem finishEqual (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (even : r 1 &&& ~~~1 = r 1) :
    RunToRet (some p) ⟨btcdRV64MemEqualBase + 354, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = if r 12 = 0 then 1 else 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size) :=
    Need.some.mpr ex
  rv_block mapped
  refine ⟨even, trivial, trivial, trivial, ?_⟩
  rw [show (1 : Word).toNat = 1 by rfl]
  simp
  have zero : (r 12).toNat = 0 ↔ r 12 = 0 := by
    exact ⟨fun h => by apply BitVec.eq_of_toNat_eq; exact h, fun h => by rw [h]; rfl⟩
  simp only [zero]
  rfl

/-- The linked runtime returns exactly zero or one, and its return
is one precisely when every one of the twenty byte pairs agrees. -/
theorem memEqual (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (left : Span p.readable a 20) (right : Span p.readable b 20)
    (distinct : a ≠ b) (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = 20)
    (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64MemEqualBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      (t.regs 10 = 0 ∨ t.regs 10 = 1) ∧
      (t.regs 10 = 1 ↔ ∀ j : Nat, j < 20 → m (a + word j) = m (b + word j))) := by
  obtain ⟨v, entry, pc, link, top, thread, heap, x, y, len, stride⟩ :=
    beginEqual mapped ex (by rw [fst, snd]; exact distinct) count
  obtain ⟨u, path, done, ra, us, ug, mem, all⟩ :=
    equalLoop (s := v) (n := 4) (by rw [heap]; exact mapped) ex (by decide) left right
      pc (x.trans fst) (y.trans snd) len stride
  have ret := finishEqual (m := u.mem) (r := u.regs)
    (by rw [mem, heap]; exact mapped) ex (by rw [ra, link]; exact even)
  obtain ⟨before, t, last, decoded, step, back, ts, tg, tm, result⟩ := ret
  rw [← done] at last
  rw [heap] at all
  refine ⟨before, t, (entry.trans path).trans last, decoded, step,
    back.trans (ra.trans link), ts.trans (us.trans top), tg.trans (ug.trans thread),
    tm.trans (mem.trans heap), ?_, ?_⟩
  · rw [result]
    split <;> simp
  · rw [result]
    split
    · rename_i yes
      exact iff_of_true rfl (all.mp yes)
    · rename_i no
      exact iff_of_false (by decide) (mt all.mpr no)

end BtcLean.Impl.ISA.RV64.Execute
