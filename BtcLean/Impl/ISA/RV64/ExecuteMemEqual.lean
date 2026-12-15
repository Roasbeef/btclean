import BtcLean.Impl.ISA.RV64.ExecuteEqualBytes

/-!
  # Short comparisons in btcd's linked RV64 runtime

  Checked claims:
  * Counts from one to 31 use complete groups and the remaining bytes.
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

private theorem compareReturn {n : Nat}
    (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (even : r 1 &&& ~~~1 = r 1)
    (run : CheckedArrives p ⟨btcdRV64MemEqualBase, r, m⟩ (fun u =>
      u.pc = btcdRV64MemEqualBase + 354 ∧ u.regs 1 = r 1 ∧ u.regs 2 = r 2 ∧
      u.regs 27 = r 27 ∧ u.mem = m ∧
      (u.regs 12 = 0 ↔ ∀ j : Nat, j < n → m (a + word j) = m (b + word j)))) :
    Returns p ⟨btcdRV64MemEqualBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      (t.regs 10 = 0 ∨ t.regs 10 = 1) ∧
      (t.regs 10 = 1 ↔ ∀ j : Nat, j < n → m (a + word j) = m (b + word j))) := by
  obtain ⟨u, path, done, ra, us, ug, mem, all⟩ := run
  have ret := finishEqual (m := u.mem) (r := u.regs)
    (by rw [mem]; exact mapped) ex (by rw [ra]; exact even)
  obtain ⟨before, t, last, decoded, step, back, ts, tg, tm, result⟩ := ret
  rw [← done] at last
  refine ⟨before, t, path.trans last, decoded, step,
    back.trans ra, ts.trans us, tg.trans ug,
    tm.trans mem, ?_, ?_⟩
  · rw [result]
    split <;> simp
  · rw [result]
    split
    · rename_i yes
      exact iff_of_true rfl (all.mp yes)
    · rename_i no
      exact iff_of_false (by decide) (mt all.mpr no)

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
  rw [heap] at all
  exact compareReturn mapped ex even ⟨u, entry.trans path, done, ra.trans link,
    us.trans top, ug.trans thread, mem.trans heap, all⟩

/-- The linked runtime returns exactly zero or one, and its return
is one precisely when every one of the first n byte pairs agrees. -/
theorem smallMemEqual {n : Nat} (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (positive : 0 < n) (small : n < 32)
    (left : Span p.readable a n) (right : Span p.readable b n)
    (distinct : a ≠ b) (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word n)
    (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64MemEqualBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      (t.regs 10 = 0 ∨ t.regs 10 = 1) ∧
      (t.regs 10 = 1 ↔ ∀ j : Nat, j < n → m (a + word j) = m (b + word j))) := by
  obtain ⟨v, entry, pc, link, top, thread, heap, x, y, len, stride⟩ :=
    shortStart mapped ex (by rw [fst, snd]; exact distinct) count positive small
  obtain ⟨u, path, done, ra, us, ug, mem, all⟩ :=
    equalBytes (s := v) (n := n) (by rw [heap]; exact mapped) ex small left right
      pc (x.trans fst) (y.trans snd) len stride
  rw [heap] at all
  exact compareReturn mapped ex even ⟨u, entry.trans path, done, ra.trans link,
    us.trans top, ug.trans thread, mem.trans heap, all⟩

end BtcLean.Impl.ISA.RV64.Execute
