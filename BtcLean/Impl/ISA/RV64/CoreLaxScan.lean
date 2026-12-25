import BtcLean.Impl.ISA.RV64.CoreHeapService
import BtcLean.Impl.ISA.RV64.CoreLaxSequence
import BtcLean.Impl.ISA.RV64.CoreLaxBytes

/-!
  # Leading zeros of the two integers in the lax DER parser on RV64

  Checked claims:
  * The parser copies the significant bytes of an integer to the end of
    its slot.
  * It gives up when more than 32 bytes are significant.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open X86 (Counts.value Counts.signed Counts.add Counts.same)
open X86.Eval.Strict (octet small)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {data : Word} {body : List UInt8}
  {s n k : Nat}

/-- The place in a slot at which `n` bytes end with the slot. -/
theorem ends_at {n c : Nat} (few : n ≤ c) :
    -word n + word c = word (c - n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

/-- The first integer: its copy, or the path with zeros. -/
theorem laxLeft (linked : Linked p m) (bytes : SigBytes p m data body)
    (bound : body.length < 2 ^ 31) (src : r 9 = data) (pos : r 15 = word s) (count : r 12 = word n)
    (other : r 23 = word k) (small2 : k < 2 ^ 31) (fit : s + n ≤ body.length) :
    CheckedArrives p ⟨laxRule + 294, r, m⟩ (fun t => ∃ z ≤ n,
      digitsAt body s n = (body.drop (s + z)).take (n - z) ∧ t.mem = m ∧
      (∀ j ∈ [2, 3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], t.regs j = r j) ∧
      if n - z ≤ 32 then t.pc = HeapService.copy.base ∧ t.regs 1 = laxRule + 316 ∧
          t.regs 10 = r 21 + word (32 - (n - z)) ∧ t.regs 11 = data + word (s + z) ∧
          t.regs 12 = word (n - z)
        else t.regs 8 = 1 ∧ t.pc = if k = 0 then laxRule + 350 else laxRule + 332) := by
  have linked0 := linked
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  induction n generalizing s r with
  | zero =>
    rv_steps 2 linked ex linked [count, src, pos, show (word 0 != 0#64) = false from by decide]
    refine ⟨_, .refl, 0, le_rfl, by simp [digitsAt], rfl, by simp [put_apply], ?_⟩
    simp only [Nat.sub_zero, Nat.zero_le, ↓reduceIte]
    refine ⟨by decide, rfl, ?_, rfl, count⟩
    exact congrArg (r 21 + ·) (ends_at (n := 0) (c := 32) (by omega))
  | succ n ih =>
    have some : (word (n + 1) != 0#64) = true := by
      rw [bne, show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
      simp
    obtain ⟨a0, b0⟩ := bytes s (by omega)
    have x0 := small body s
    have test : (word (octet body s) != 0#64) = !decide (octet body s = 0) := by
      rw [bne, show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
    by_cases zero : octet body s = 0
    · rw [decide_eq_true zero] at test
      have less : word (n + 1) + 18446744073709551615#64 = word n := less_word (k := 1) (by omega)
      have more : word s + 1#64 = word (s + 1) := Counts.add s 1
      suffices CheckedArrives p ⟨laxRule + 294, r, m⟩ (fun t => t.pc = laxRule + 294 ∧
          t.regs 15 = word (s + 1) ∧ t.regs 12 = word n ∧ t.mem = m ∧
          ∀ j ∈ [2, 3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], t.regs j = r j) by
        obtain ⟨t, path, pc, pos1, count1, mem, hold⟩ := this
        obtain ⟨pc0, r1, m1⟩ := t
        dsimp only at *
        subst pc mem
        obtain ⟨w, path2, z, le, eq, mem, hold2, rest⟩ := ih
          ((hold 9 (by simp)).trans src) pos1 count1 ((hold 23 (by simp)).trans other) (by omega)
        refine ⟨w, path.trans path2, z + 1, by omega, ?_, mem,
          fun j mem => (hold2 j mem).trans (hold j mem), ?_⟩
        · rw [digits_zero (by omega) zero, eq, show s + 1 + z = s + (z + 1) by omega,
            show n + 1 - (z + 1) = n - z by omega]
        · rw [show n + 1 - (z + 1) = n - z by omega, show s + (z + 1) = s + 1 + z by omega,
            ← hold 21 (by simp)]
          exact rest
      rv_steps 3 linked ex linked [count, some, src, pos, b0, test, less, more] 294
      exact ⟨_, .refl, rfl, rfl, rfl, rfl, by simp [put_apply]⟩
    · rw [decide_eq_false zero] at test
      have value := Counts.value (n := n + 1) (by omega)
      by_cases few : n + 1 ≤ 32
      · rv_steps 4 linked ex linked [count, some, src, pos, b0, test, value, few]
        refine ⟨_, .refl, 0, by omega, digits_some (by omega) zero, rfl, by simp [put_apply], ?_⟩
        rw [ite_eq_left (by simpa using few)]
        refine ⟨by dsimp only; decide, rfl, ?_, rfl, count⟩
        exact congrArg (r 21 + ·) (ends_at few)
      · have test2 : (word k != 0#64) = !decide (k = 0) := by
          rw [bne, show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
        by_cases none : k = 0
        · rw [decide_eq_true none] at test2
          rv_steps 5 linked ex linked [count, some, src, pos, b0, test, value, few, other,
            test2] 350
          refine ⟨_, .refl, 0, by omega, digits_some (by omega) zero, rfl, by simp [put_apply], ?_⟩
          rw [ite_eq_right (by simpa using few), ite_eq_left none]
          exact ⟨rfl, rfl⟩
        · rw [decide_eq_false none] at test2
          rv_steps 4 linked ex linked [count, some, src, pos, b0, test, value, few, other,
            test2] 332
          refine ⟨_, .refl, 0, by omega, digits_some (by omega) zero, rfl, by simp [put_apply], ?_⟩
          rw [ite_eq_right (by simpa using few), ite_eq_right none]
          exact ⟨rfl, rfl⟩

/-- The second integer, which is not empty: its copy, or the path with zeros. -/
theorem laxRight (linked : Linked p m) (bytes : SigBytes p m data body)
    (bound : body.length < 2 ^ 31) (src : r 9 = data) (pos : r 22 = word s) (count : r 23 = word n)
    (fit : s + n ≤ body.length) (more : 0 < n) :
    CheckedArrives p ⟨laxRule + 332, r, m⟩ (fun t => ∃ z ≤ n,
      digitsAt body s n = (body.drop (s + z)).take (n - z) ∧ t.mem = m ∧
      (∀ j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 24, 25, 26, 27], t.regs j = r j) ∧
      if n - z ≤ 32 then t.pc = HeapService.copy.base ∧ t.regs 1 = laxRule + 550 ∧
          t.regs 10 = r 21 + word (64 - (n - z)) ∧ t.regs 11 = data + word (s + z) ∧
          t.regs 12 = word (n - z)
        else t.pc = laxRule + 350) := by
  have linked0 := linked
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  induction n generalizing s r with
  | zero => omega
  | succ n ih =>
    obtain ⟨a0, b0⟩ := bytes s (by omega)
    have x0 := small body s
    have test : (word (octet body s) == 0#64) = decide (octet body s = 0) := by
      rw [show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
    by_cases zero : octet body s = 0
    · rw [decide_eq_true zero] at test
      have less : word (n + 1) + 18446744073709551615#64 = word n := less_word (k := 1) (by omega)
      have next : word s + 1#64 = word (s + 1) := Counts.add s 1
      have last : (word n == 0#64) = decide (n = 0) := by
        rw [show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
      by_cases none : n = 0
      · subst none
        rv_steps 3 linked ex linked [count, src, pos, b0, test, less, next,
          show (word 0 == 0#64) = true from by decide]
        refine ⟨_, .refl, 1, le_rfl, ?_, rfl, by simp [put_apply], ?_⟩
        · rw [digits_zero (by omega) zero]
          simp [digitsAt]
        · simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte]
          refine ⟨by decide, rfl, ?_, rfl, rfl⟩
          exact congrArg (r 21 + ·) (ends_at (n := 0) (c := 64) (by omega))
      · rw [decide_eq_false none] at last
        suffices CheckedArrives p ⟨laxRule + 332, r, m⟩ (fun t => t.pc = laxRule + 332 ∧
            t.regs 22 = word (s + 1) ∧ t.regs 23 = word n ∧ t.mem = m ∧
            ∀ j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 24, 25, 26, 27], t.regs j = r j) by
          obtain ⟨t, path, pc, pos1, count1, mem, hold⟩ := this
          obtain ⟨pc0, r1, m1⟩ := t
          dsimp only at *
          subst pc mem
          obtain ⟨w, path2, z, le, eq, mem, hold2, rest⟩ := ih
            ((hold 9 (by simp)).trans src) pos1 count1 (by omega) (by omega)
          refine ⟨w, path.trans path2, z + 1, by omega, ?_, mem,
            fun j mem => (hold2 j mem).trans (hold j mem), ?_⟩
          · rw [digits_zero (by omega) zero, eq, show s + 1 + z = s + (z + 1) by omega,
              show n + 1 - (z + 1) = n - z by omega]
          · rw [show n + 1 - (z + 1) = n - z by omega, show s + (z + 1) = s + 1 + z by omega,
              ← hold 21 (by simp)]
            exact rest
        rv_steps 2 linked ex linked [count, src, pos, b0, test, less, next, last] 332
        exact ⟨_, .refl, rfl, rfl, rfl, rfl, by simp [put_apply]⟩
    · rw [decide_eq_false zero] at test
      have value := Counts.value (n := n + 1) (by omega)
      by_cases few : n + 1 ≤ 32
      · rv_steps 3 linked ex linked [count, src, pos, b0, test, value, few]
        refine ⟨_, .refl, 0, by omega, digits_some (by omega) zero, rfl, by simp [put_apply], ?_⟩
        rw [ite_eq_left (by simp only [Nat.sub_zero]; omega)]
        refine ⟨by dsimp only; decide, rfl, ?_, rfl, rfl⟩
        exact congrArg (r 21 + ·) (ends_at (by omega))
      · rv_steps 2 linked ex linked [count, src, pos, b0, test, value, few] 350
        refine ⟨_, .refl, 0, by omega, digits_some (by omega) zero, rfl, by simp [put_apply], ?_⟩
        rw [ite_eq_right (by simpa using few)]

end BtcLean.Impl.ISA.RV64.CoreSpend
