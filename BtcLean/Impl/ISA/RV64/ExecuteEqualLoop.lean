import BtcLean.Impl.ISA.RV64.ExecuteEqualFour

/-!
  # Complete twenty-byte comparisons in btcd's linked RV64 runtime

  Checked claims:
  * Each matching group consumes exactly four bytes.
  * The comparison reaches its final test with a zero remaining count
    exactly when all the requested bytes match.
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

variable {n : Nat}

/-- After comparing a matching group the count drops by four. The
last group reaches the return test and all others enter the next group. -/
theorem equalAdvance (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (small : n ≤ 4) (count : r 12 = word (4 * (n + 1))) (stride : r 23 = 4) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 318, r, m⟩ (fun t =>
      t.pc = btcdRV64MemEqualBase + (if n = 0 then 354 else 270) ∧
      t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 + 4 ∧ t.regs 11 = r 11 + 4 ∧
      t.regs 12 = word (4 * n) ∧ t.regs 23 = 4) := by
  rv_block mapped
  rw [count, stride]
  have rem : word (4 * (n + 1)) + (-4) = word (4 * n) := by
    rw [Nat.mul_succ, word, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [rem]
  by_cases last : n = 0
  · subst n
    rw [ite_eq_right (by decide)]
    rv_block mapped
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, stride⟩
  have test : ∀ j : Fin 5, j.val ≠ 0 →
      (4#64).toInt ≤ (word (4 * j.val)).toInt := by decide +kernel
  rw [ite_eq_left (by exact decide_eq_true (test ⟨n, by omega⟩ last))]
  exact ⟨_, .refl, by rw [ite_eq_right last]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, stride⟩


private theorem allPairs {j : Nat}
    (first : ∀ j : Nat, j < 4 → m (a + word j) = m (b + word j)) :
    (∀ i : Nat, i < j → m (a + 4 + word i) = m (b + 4 + word i)) ↔
      ∀ i : Nat, i < 4 + j → m (a + word i) = m (b + word i) := by
  have add (x : Word) (i : Nat) : x + 4 + word i = x + word (4 + i) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  constructor
  · intro h i hi
    by_cases lt : i < 4
    · exact first i lt
    have next := h (i - 4) (by omega)
    rwa [add, add, Nat.add_sub_of_le (by omega)] at next
  · intro h i hi
    rw [add, add]
    exact h _ (by omega)

/-- For one to five groups the checked comparison reaches its return
test with a zero counter exactly when all byte pairs agree. -/
theorem equalLoop (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual s.mem)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (small : n ≤ 4) (left : Span p.readable a (4 * (n + 1)))
    (right : Span p.readable b (4 * (n + 1))) (pc : s.pc = btcdRV64MemEqualBase + 270)
    (fst : s.regs 10 = a) (snd : s.regs 11 = b)
    (count : s.regs 12 = word (4 * (n + 1))) (stride : s.regs 23 = 4) :
    CheckedArrives p s (fun t =>
      t.pc = btcdRV64MemEqualBase + 354 ∧ t.regs 1 = s.regs 1 ∧
      t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧ t.mem = s.mem ∧
      (t.regs 12 = 0 ↔ ∀ j : Nat, j < 4 * (n + 1) → s.mem (a + word j) = s.mem (b + word j))) := by
  induction n using Nat.strong_induction_on generalizing s a b with
  | h n ih =>
    have init (x : Word) (read : Span p.readable x (4 * (n + 1))) : Span p.readable x 4 := by
      simpa [word] using read.field 0 4 (by omega)
    obtain ⟨v, run, link, top, g, mem, x, y, c, w, choice⟩ :=
      equalFour mapped ex (init a left) (init b right) fst snd
    rw [← pc] at run
    rcases choice with ⟨next, same⟩ | ⟨done, bad⟩
    · obtain ⟨u, step, target, ul, us, ug, um, ux, uy, uc, uw⟩ :=
        equalAdvance (m := v.mem) (by rw [mem]; exact mapped) ex small
          (c.trans count) (w.trans stride)
      rw [← next] at step
      have bytes := um.trans mem
      cases n with
      | zero =>
        exact ⟨u, run.trans step, target, ul.trans link, us.trans top, ug.trans g, bytes,
          ⟨fun _ => same, fun _ => uc⟩⟩
      | succ n =>
        obtain ⟨t, more, done, tl, ts, tg, tm, all⟩ := ih n (by omega)
          (s := u) (a := a + 4) (b := b + 4) (by rw [bytes]; exact mapped) (by omega)
          (left.field 4 _ (by omega)) (right.field 4 _ (by omega)) target
          (by rw [ux, x]) (by rw [uy, y]) uc uw
        rw [bytes] at all
        refine ⟨t, (run.trans step).trans more, done, tl.trans (ul.trans link),
          ts.trans (us.trans top), tg.trans (ug.trans g), tm.trans bytes, ?_⟩
        rw [show 4 * (n + 1 + 1) = 4 + 4 * (n + 1) by omega]
        exact all.trans (allPairs same)
    · refine ⟨v, run, done, link, top, g, mem, ?_⟩
      have pos : ∀ k : Fin 5, word (4 * (k.val + 1)) ≠ 0 := by decide +kernel
      exact ⟨fun zero => False.elim (pos ⟨n, by omega⟩ ((c.trans count).symm.trans zero)),
        fun all => False.elim (bad fun j hj => all j (by omega))⟩


end BtcLean.Impl.ISA.RV64.Execute
