import BtcLean.Impl.ISA.RV64.CoreLaxBytes

/-!
  # The outer header in the lax DER parser on RV64

  Checked claims:
  * The parser stops where the reference rule for the outer header does.
  * On success its cursor stands behind the header.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open X86 (Counts.value Counts.signed Counts.add Counts.same)
open X86.Eval.Strict (octet small)
open X86.Eval.PubKey (sequenceBytes)

set_option maxRecDepth 65536

/-- The entry of ecdsa_signature_parse_der_lax. -/
abbrev laxRule : Word := coreRV64ParseDerLaxBase

variable {p : Permissions} {m : Memory} {r : Nat → Word} {data : Word} {body : List UInt8}

/-- The registers that the header tests keep. -/
def LaxKept (r q : Nat → Word) : Prop :=
  ∀ j ∈ [2, 3, 4, 9, 18, 19, 20, 21, 24, 25, 26, 27], q j = r j

/-- Two groups of tests keep them. -/
theorem LaxKept.trans {q v : Nat → Word} (h : LaxKept r q) (k : LaxKept q v) : LaxKept r v :=
  fun j mem => (k j mem).trans (h j mem)

/-- A malformed header leads to the exit with zero. -/
def LaxBad (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = laxRule + 98 ∧ t.regs 10 = 0 ∧ LaxKept r t.regs ∧ t.mem = m

/-- The sign test of a byte. -/
theorem signTest {n : Nat} (byte : n < 256) :
    decide (((((((word n).truncate 32 <<< 24).signExtend 64).truncate 32).sshiftRight 24).signExtend
      64).toInt < (0#64).toInt) = !decide (n < 128) := by
  have all : ∀ j : Fin 256, decide ((((((((word j.val).truncate 32 <<< 24).signExtend 64).truncate
      32).sshiftRight 24).signExtend 64).toInt < (0#64).toInt)) = !decide (j.val < 128) := by
    decide +kernel
  exact all ⟨n, byte⟩

/-- Subtraction of a small count. -/
theorem less_word {n k : Nat} (le : k ≤ n) : word n + -word k = word (n - k) := by
  conv_lhs => rw [show n = n - k + k by omega]
  rw [← Counts.add, BitVec.add_assoc, BitVec.add_right_neg]
  exact BitVec.add_zero _

/-- The outer header is read. -/
theorem laxSequence (linked : Linked p m) (bytes : SigBytes p m data body)
    (bound : body.length < 2 ^ 31) (total : r 8 = word body.length) (src : r 9 = data) :
    CheckedArrives p ⟨laxRule + 82, r, m⟩ (fun t =>
      (sequenceBytes body = none ∧ LaxBad r m t) ∨
      ∃ q ≤ body.length, sequenceBytes body = some (body.drop q) ∧ t.pc = laxRule + 158 ∧
        t.regs 15 = word q ∧ t.regs 8 = word body.length ∧ LaxKept r t.regs ∧ t.mem = m) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  have none : (word body.length == 0#64) = decide (body.length = 0) :=
    Counts.same (k := 0) (by omega) (by decide)
  by_cases zero : body.length = 0
  · rw [decide_eq_true zero] at none
    rv_steps 1 linked ex linked [total, src, none] 98
    exact ⟨_, .refl, .inl ⟨by rw [List.length_eq_zero_iff.mp zero]; rfl, rfl, rfl,
      by simp [LaxKept, put_apply], rfl⟩⟩
  rw [decide_eq_false zero] at none
  obtain ⟨a0, b0⟩ := bytes 0 (by omega)
  rw [show data + word 0 = data from BitVec.add_zero _] at a0 b0
  have tag : (word (octet body 0) == 48#64) = decide (octet body 0 = 48) :=
    Counts.same (k := 48) (by have := small body 0; omega) (by decide)
  by_cases good : octet body 0 = 48
  case neg =>
    rw [decide_eq_false good] at tag
    rv_steps 2 linked ex linked [total, src, none, b0, tag] 98
    exact ⟨_, .refl, .inl ⟨sequence_bad (by omega) good, rfl, rfl,
      by simp [LaxKept, put_apply], rfl⟩⟩
  rw [decide_eq_true good] at tag
  have one : (word body.length == 1#64) = decide (body.length = 1) :=
    Counts.same (k := 1) (by omega) (by decide)
  by_cases single : body.length = 1
  · rw [decide_eq_true single] at one
    rv_steps 3 linked ex linked [total, src, none, b0, tag, one] 98
    refine ⟨_, .refl, .inl ⟨?_, rfl, rfl, by simp [LaxKept, put_apply], rfl⟩⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp single
    simp only [sequenceBytes, Der.skipSequenceLength, ite_self]
  rw [decide_eq_false single] at one
  obtain ⟨a1, b1⟩ : _ ∧ readLE m (data + 1#64) 1 = _ := bytes 1 (by omega)
  have x1 := small body 1
  have sign := signTest x1
  have rule := sequence_at (by omega) good
  by_cases short : octet body 1 < 128
  · rw [decide_eq_true short] at sign
    rv_steps 4 linked ex linked [total, src, none, b0, tag, one, b1, sign] 158
    exact ⟨_, .refl, .inr ⟨2, by omega, by rw [rule, ite_eq_left short], rfl, rfl, total,
      by simp [LaxKept, put_apply], rfl⟩⟩
  rw [decide_eq_false short] at sign
  rw [ite_eq_right short] at rule
  have two : word body.length + 18446744073709551614#64 = word (body.length - 2) :=
    less_word (k := 2) (by omega)
  have high : word (octet body 1) + 18446744073709551488#64 = word (octet body 1 - 128) :=
    less_word (k := 128) (by omega)
  have value1 := Counts.value (n := body.length - 2) (by omega)
  have value2 := Counts.value (n := octet body 1 - 128) (by omega)
  by_cases fit : octet body 1 - 128 ≤ body.length - 2
  · rw [ite_eq_left fit] at rule
    have next : word (octet body 1) + 18446744073709551490#64 =
        word (2 + (octet body 1 - 128)) := by
      rw [show 2 + (octet body 1 - 128) = octet body 1 - 126 by omega]
      exact less_word (k := 126) (by omega)
    rv_steps 6 linked ex linked [total, src, none, b0, tag, one, b1, sign, two, high, value1,
      value2, Nat.not_lt.mpr fit, next] 158
    exact ⟨_, .refl, .inr ⟨2 + (octet body 1 - 128), by omega, rule, rfl, rfl, total,
      by simp [LaxKept, put_apply], rfl⟩⟩
  · rw [ite_eq_right fit] at rule
    rv_steps 5 linked ex linked [total, src, none, b0, tag, one, b1, sign, two, high, value1,
      value2, Nat.not_le.mp fit] 98
    exact ⟨_, .refl, .inl ⟨rule, rfl, rfl, by simp [LaxKept, put_apply], rfl⟩⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
