import BtcLean.Impl.ISA.RV64.ExecuteEqualShort

/-!
  # The complete short comparison loop of the linked RV64 runtime

  Checked claims:
  * A tail of up to three bytes leaves a zero count exactly on equality.
  * The full four-byte groups and their tail preserve that equivalence
    for every length below 32, including mismatches in any group.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

variable {a b : Word}

/-- The byte loop observes the entire remaining range or stops as
soon as its loads expose a mismatch, leaving a positive count. -/
theorem equalTail (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual s.mem)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (small : n < 4) (left : Span p.readable a n) (right : Span p.readable b n)
    (pc : s.pc = btcdRV64MemEqualBase + 328) (fst : s.regs 10 = a) (snd : s.regs 11 = b)
    (count : s.regs 12 = word n) :
    CheckedArrives p s (fun t =>
      t.pc = btcdRV64MemEqualBase + 354 ∧ t.regs 1 = s.regs 1 ∧
      t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧ t.mem = s.mem ∧
      (t.regs 12 = 0 ↔ ∀ j : Nat, j < n → s.mem (a + word j) = s.mem (b + word j))) := by
  induction n generalizing s a b with
  | zero =>
    obtain ⟨t, run, done, same, mem⟩ := equalEmpty mapped ex (r := s.regs) count
    rw [← pc] at run
    exact ⟨t, run, done, by rw [same], by rw [same], by rw [same], mem,
      ⟨fun _ _ hi => by omega, fun _ => by rw [same, count]; rfl⟩⟩
  | succ n ih =>
    obtain ⟨v, run, link, top, g, mem, choice⟩ :=
      equalOne mapped ex left right fst snd count (by omega)
    rw [← pc] at run
    rcases choice with ⟨same, site, x, y, k⟩ | ⟨bad, done, pos⟩
    · obtain ⟨t, more, done, tl, ts, tg, tm, all⟩ := ih (s := v) (a := a + 1)
        (b := b + 1) (by rw [mem]; exact mapped) (by omega) (left.field 1 n (by omega))
        (right.field 1 n (by omega)) site x y k
      rw [mem] at all
      refine ⟨t, run.trans more, done, tl.trans link, ts.trans top, tg.trans g, tm.trans mem, ?_⟩
      rw [Nat.add_comm n 1]
      apply all.trans
      apply equalRemainder (m := s.mem) (n := n) (k := 1) (a := a) (b := b)
      intro j hj
      simpa [word, show j = 0 by omega] using same
    · exact ⟨v, run, done, link, top, g, mem, fun zero => False.elim (pos zero),
        fun all => False.elim (bad (by simpa [word] using all 0 (by omega)))⟩

/-- The comparison of fewer than 32 bytes reaches the zero-count
test with the original memory and a zero count exactly on equality. -/
theorem equalBytes (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual s.mem)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (small : n < 32) (left : Span p.readable a n) (right : Span p.readable b n)
    (pc : s.pc = shortSite n) (fst : s.regs 10 = a) (snd : s.regs 11 = b)
    (count : s.regs 12 = word n) (stride : s.regs 23 = 4) :
    CheckedArrives p s (fun t =>
      t.pc = btcdRV64MemEqualBase + 354 ∧ t.regs 1 = s.regs 1 ∧
      t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧ t.mem = s.mem ∧
      (t.regs 12 = 0 ↔ ∀ j : Nat, j < n → s.mem (a + word j) = s.mem (b + word j))) := by
  induction n using Nat.strong_induction_on generalizing s a b with
  | h n ih =>
    by_cases short : n < 4
    · exact equalTail mapped ex short left right (by simpa [shortSite, short] using pc)
        fst snd count
    rw [shortSite, ite_eq_right short] at pc
    have init (x : Word) (read : Span p.readable x n) : Span p.readable x 4 := by
      simpa [word] using read.field 0 4 (by omega)
    obtain ⟨v, run, link, top, g, mem, x, y, c, w, choice⟩ :=
      equalFour mapped ex (init a left) (init b right) fst snd
    rw [← pc] at run
    rcases choice with ⟨next, same⟩ | ⟨done, bad⟩
    · obtain ⟨u, step, target, ul, us, ug, um, ux, uy, uc, uw⟩ :=
        shortAdvance (m := v.mem) (n := n - 4) (by rw [mem]; exact mapped) ex (by omega)
          (by rw [c, count, Nat.sub_add_cancel (by omega)]) (w.trans stride)
      rw [← next] at step
      have bytes := um.trans mem
      obtain ⟨t, more, done, tl, ts, tg, tm, all⟩ := ih (n - 4) (by omega)
        (s := u) (a := a + 4) (b := b + 4) (by rw [bytes]; exact mapped) (by omega)
        (left.field 4 _ (by omega)) (right.field 4 _ (by omega)) target
        (by rw [ux, x]) (by rw [uy, y]) uc uw
      rw [bytes] at all
      refine ⟨t, (run.trans step).trans more, done, tl.trans (ul.trans link),
        ts.trans (us.trans top), tg.trans (ug.trans g), tm.trans bytes, ?_⟩
      have merged := all.trans (equalRemainder (n := n - 4) same)
      rwa [Nat.add_sub_of_le (by omega : 4 ≤ n)] at merged
    · refine ⟨v, run, done, link, top, g, mem, ?_⟩
      exact ⟨fun zero => False.elim (equalCount_ne (by omega) small
        ((c.trans count).symm.trans zero)),
        fun all => False.elim (bad fun j hj => all j (by omega))⟩

end BtcLean.Impl.ISA.RV64.Execute
