import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteCompare

/-!
  # The length test before each comparison

  The scan loads the tagged pattern size once per opcode. It then
  compares the pattern length with the remaining script code, separately
  for an inline and an external pattern.

  Checked claims:
  * The registers hold both lengths exactly.
  * A pattern longer than the remaining script code never matches.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open KeyHash (deleteFrame DeleteLive pushObject codeCount patternCount patternUnbias
  patternCount_small patternData payloadDistinct)
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {size cursor len removed n : Nat}
  {data : Word} {s t : State}

/-- The registers at a comparison: the working registers, the remaining
script code length and the tagged and plain pattern length. -/
def Measured (r q : Nat → Word) (size cursor len removed n : Nat) : Prop :=
  Regs r q size cursor len removed ∧ q 9 = word (size - cursor) ∧
    q 18 = word (size - cursor) ∧ q 16 = word (patternCount n) ∧
    (n ≤ 28 → q 17 = word n ∧ q 29 = pushObject + word n) ∧
    (28 < n → q 6 = word n ∧ q 28 = word n)

/-- The branch that compares the pattern length for this storage. -/
def testPC (n : Nat) : Word := coreRV64FindAndDeleteBase + (if n ≤ 28 then 388 else 240)

theorem measure
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Regs r q size cursor len removed) (locals : Locals m size cursor)
    (count : readLE m (pushObject + 28) 4 = word (patternCount n))
    (limit : n ≤ 523) (le : cursor ≤ size) (bound : size ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 198, q, m⟩ (fun t =>
      t.pc = testPC n ∧ Measured r t.regs size cursor len removed n ∧ t.mem = m) := by
  obtain ⟨cursors, old⟩ := regs
  have held := cursors
  obtain ⟨⟨top, gp, tp, pattern, obj⟩, _, found, cap, stop, op⟩ := held
  have few := patternCount_small limit
  have value : (word (patternCount n)).toNat = patternCount n := word_toNat (by omega)
  have rest : codeAt size size - codeAt size cursor = word (size - cursor) := by
    have := codeAt_sub size cursor (size - cursor)
    rwa [Nat.add_sub_cancel' le] at this
  rv_window mapped ex
  rw [pattern, count, top, locals.2.2, stop, cap, rest,
    Tokenizer.extend_small (by omega : patternCount n < 2 ^ 31),
    Tokenizer.extend_small (by omega : size - cursor < 2 ^ 31), value,
    show (28 : Word).toNat = 28 from rfl]
  refine ⟨access (by decide), access (by decide), _, .refl, ?_,
    ⟨⟨⟨⟨top, gp, tp, pattern, obj⟩, rfl, found, cap, stop, op⟩, old⟩, rfl, rfl, rfl, ?_, ?_⟩, rfl⟩
  · dsimp only
    have discr : patternCount n ≤ 28 ↔ n ≤ 28 := by
      unfold patternCount
      split <;> omega
    simp only [decide_eq_true_eq, discr, testPC]
    split <;> rfl
  · intro small
    have plain : patternCount n = n := ite_eq_left small
    rw [plain, word_low (by omega)]
    exact ⟨rfl, rfl⟩
  intro large
  have biased : patternCount n = n + 29 := ite_eq_right (by omega)
  rw [biased]
  exact ⟨patternUnbias limit, unbias (len := n) (by omega)⟩

/-- The state that starts the byte loop for a pattern that fits. -/
def Comparing (r : Nat → Word) (data : Word) (size cursor len removed n : Nat) (t : State) :
    Prop :=
  t.pc = coreRV64FindAndDeleteBase + 270 ∧ Measured r t.regs size cursor len removed n ∧
    t.regs 10 = word n ∧ t.regs 11 = data + word n ∧ t.regs 14 = codeAt size cursor ∧
    t.regs 15 = data

/-- The length test either gives up or starts the byte loop. -/
theorem compareLength
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Measured r q size cursor len removed n) (base : data = patternData n)
    (ptr : 28 < n → readLE m pushObject 8 = signatureBuffer)
    (pos : 0 < n) (limit : n ≤ 523) (bound : size ≤ 10000) :
    CheckedArrives permissions ⟨testPC n, q, m⟩ (fun t =>
      (if n ≤ size - cursor then Comparing r data size cursor len removed n t
        else t.pc = coreRV64FindAndDeleteBase + 282 ∧
          Measured r t.regs size cursor len removed n) ∧ t.mem = m) := by
  have rest : (word (size - cursor)).toNat = size - cursor := word_toNat (by omega)
  have size' : (word n).toNat = n := word_toNat (by omega)
  have held := regs
  obtain ⟨⟨⟨⟨top, gp, tp, pattern, obj⟩, cur, found, cap, stop, op⟩, old⟩, nine, left, tag,
    inline, external⟩ := held
  have diff : (data + word n == data) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    have := (Core.Copy.ptr_eq data (n := n) (by omega) (Nat.zero_le n)).not.mpr pos.ne'
    simpa [word] using this
  unfold testPC
  by_cases small : n ≤ 28
  · obtain ⟨plain, last⟩ := inline small
    rw [ite_eq_left small]
    rw [patternData, ite_eq_left small] at base
    subst base
    rv_window mapped ex
    rw [left, plain, rest, size']
    by_cases fit : n ≤ size - cursor
    · simp only [ite_eq_left fit]
      rw [ite_eq_right (by simp; omega)]
      rv_window mapped ex
      rv_window mapped ex
      rw [pattern, last, diff, ite_eq_right Bool.false_ne_true]
      rv_window mapped ex
      exact ⟨_, .refl, ⟨rfl, ⟨⟨⟨⟨top, gp, tp, pattern, obj⟩, cur, found, cap, stop, op⟩, old⟩,
        nine, left, tag, inline, external⟩, plain, rfl, cur, rfl⟩, rfl⟩
    simp only [ite_eq_right fit]
    rw [ite_eq_left (by simp; omega)]
    exact ⟨_, .refl, ⟨rfl, regs⟩, rfl⟩
  obtain ⟨plain, low⟩ := external (by omega)
  rw [ite_eq_right small]
  rw [patternData, ite_eq_right small] at base
  subst base
  rv_window mapped ex
  rw [left, plain, rest, size']
  by_cases fit : n ≤ size - cursor
  · simp only [ite_eq_left fit]
    rw [ite_eq_right (by simp; omega)]
    rv_window mapped ex
    rw [pattern, ptr (by omega), low, diff, ite_eq_right Bool.false_ne_true]
    refine ⟨access (by decide), ?_⟩
    rv_window mapped ex
    exact ⟨_, .refl, ⟨rfl, ⟨⟨⟨⟨top, gp, tp, pattern, obj⟩, cur, found, cap, stop, op⟩, old⟩,
      nine, left, tag, inline, external⟩, plain, rfl, cur, rfl⟩, rfl⟩
  simp only [ite_eq_right fit]
  rw [ite_eq_left (by simp; omega)]
  exact ⟨_, .refl, ⟨rfl, regs⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
