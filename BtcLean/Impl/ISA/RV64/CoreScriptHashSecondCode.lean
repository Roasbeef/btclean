import BtcLean.Impl.ISA.RV64.CoreScriptHashTestCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashTopCode

/-!
  # The test of the top element after the redeem script on RV64

  VerifyScript has a second copy of the Boolean test, for the stack that the
  redeem script has left.

  Checked claims:
  * The test agrees with the reference function `castToBool`.
  * An empty stack counts as false.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool castToBool_zero_cons)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word} {out a data x y z : Word}
  {bytes : List UInt8} {i left n : Nat}

/-- The registers around the redeem script. The three words of the header of
the copy are in registers. -/
def VerifyCall.tried (R : VerifyCall) (x y z : Word) : List (Nat × Word) :=
  R.held ++ [(9, R.flags), (26, R.sp + 56#64), (21, 1), (25, witnessFlag R.flags), (23, x),
    (22, y), (27, z)]

/-- The registers one by one. -/
theorem triedRegs (h : Regs (R.tried x y z) r) : r 2 = R.sp ∧ r 3 = R.g 3 ∧ r 4 = R.g 4 ∧
  r 24 = R.cell ∧
    r 8 = R.err ∧ r 18 = R.witness ∧ r 19 = R.sig ∧ r 20 = R.checker ∧ r 9 = R.flags ∧
    r 26 = R.sp + 56#64 ∧ r 21 = 1 ∧ r 25 = witnessFlag R.flags ∧
    r 23 = x ∧ r 22 = y ∧ r 27 = z := by
  simpa [Regs, VerifyCall.tried, VerifyCall.held, VerifyCall.live] using h

/-- Show that a step keeps the registers around the redeem script. -/
local macro "second_kept" : tactic => `(tactic| simp [VerifyCall.tried, VerifyCall.held,
  VerifyCall.live, put_apply])

/-- The search for the first byte that is not zero. -/
private theorem secondLoop (linked : Linked p m) (hold : Regs (R.tried x y z) r) (at_ : r 11 = data)
    (count : r 12 = word bytes.length) (index : r 14 = word i) (same : r 15 = word i)
    (small : bytes.length ≤ 520) (can : Span p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨verifyEntry + 1520, r, m⟩ fun t =>
      t.pc = verifyEntry + (if castToBool (bytes.drop i) then 1544 else 1602) ∧
      Regs (R.tried x y z) t.regs ∧ t.mem = m := by
  induction left generalizing i r with
  | zero => omega
  | succ left hyp =>
    have lt : i < bytes.length := by omega
    have byte := slice_byte from_ lt
    have load : DataAccess p.readable (data + word i) 1 :=
      ⟨Nat.mod_one _, can.field i 1 (by omega)⟩
    have next : BitVec.signExtend 64 (BitVec.truncate 32 (word i + 1#64)) = word (i + 1) :=
      CoreEval.addSigned (by omega)
    rw [List.drop_eq_getElem_cons lt]
    refine enterPiece .redeem 472 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex linked [at_, count, index, same, Btcd.RiscV.readByte, byte, byteZero]
    by_cases zero : bytes[i] = 0
    · rw [zero, castToBool_zero_cons]
      simp only [decide_true, ↓reduceIte]
      rv_steps 1 code ex linked [at_, count, index, same, next, shifts (n := i + 1) (by omega),
        X86.Counts.value (show i + 1 < 2 ^ 64 by omega),
        X86.Counts.value (show bytes.length < 2 ^ 64 by omega)]
      by_cases last : i + 1 < bytes.length
      · simp only [Nat.not_le.mpr last, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hyp (keepRegs hold (by second_kept)) at_ count rfl rfl (by omega) (by omega)
      · simp only [Nat.le_of_not_lt last, decide_true, ↓reduceIte]
        rw [List.drop_eq_nil_of_le (by omega)]
        exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by second_kept), rfl⟩
    · simp only [zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      have ends : (word i == word bytes.length + 18446744073709551615#64) =
          decide (bytes.drop (i + 1) = []) := by
        rw [Bool.beq_comm, X86.lastByte lt small, decide_eq_decide, List.drop_eq_nil_iff]
        omega
      rw [X86.castToBool_some zero]
      rv_steps 1 code ex linked [at_, count, index, same, bne, ends]
      by_cases last : bytes.drop (i + 1) = []
      · simp only [last, decide_true, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rv_steps 1 code ex linked [byteSign]
        by_cases sign : bytes[i] = 0x80
        · simp only [sign, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by second_kept), rfl⟩
        · simp only [sign, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by second_kept), rfl⟩
      · simp only [last, decide_false, Bool.false_and, Bool.not_false, ↓reduceIte]
        exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by second_kept), rfl⟩

/-- The top element is tested. -/
theorem secondTest (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs (R.tried x y
  z) r)
    (first : readLE m (R.sp + 56#64) 8 = out)
    (last : readLE m (R.sp + 64#64) 8 = out + word (24 * n)) (few : n ≤ 8000512)
    (top : TopFacts p m out a bytes n) :
    CheckedArrives p ⟨verifyEntry + 1478, r, m⟩ fun t =>
      t.pc = verifyEntry + (if 0 < n ∧ castToBool bytes then 1544 else 1602) ∧
      Regs (R.tried x y z) t.regs ∧ t.mem = m := by
  have whole := linked
  have r2 := (triedRegs hold).1
  refine enterPiece .redeem 430 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  by_cases none : n = 0
  · subst none
    have same : (out == out + word (24 * 0)) = true := by simp [word]
    rv_steps 1 code ex room [r2, first, last, same, ↓reduceIte]
    exact ⟨_, .refl, by simp only [false_and, ↓reduceIte]; decide, keepRegs hold (by second_kept),
      rfl⟩
  obtain ⟨read, even, head, stop, small, can, from_⟩ := top (by omega)
  have other : (out == out + word (24 * n)) = false := by
    rw [Bool.beq_comm]
    exact X86.Counts.differ out (n := 24 * n) (by omega) (by omega)
  obtain ⟨below, below'⟩ := below_end (out := out) none
  have s8 := field_access read even 8#64 8 (by decide) (by decide)
  have s0 := first_access read even 8 (by decide) (by decide)
  rw [BitVec.add_assoc] at stop s8
  have different : (a + word bytes.length == a) = decide (bytes.length = 0) := by
    by_cases empty : bytes.length = 0
    · simp [empty, word]
    · rw [X86.Counts.differ a (by omega) (by omega), decide_eq_false empty]
  rv_steps 1 code ex room [r2, first, last, other, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r2, first, last, below, below', head, stop, X86.Counts.distance,
    different, bne]
  by_cases empty : bytes.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp empty
    simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room []
    exact ⟨_, .refl, by
      dsimp only
      rw [ite_eq_right (fun both => absurd both.2 (by decide))]
      decide, keepRegs hold (by second_kept), rfl⟩
  · simp only [empty, decide_false, Bool.not_false, ↓reduceIte]
    have test : (0 < n ∧ castToBool bytes = true) = (castToBool (bytes.drop 0) = true) := by
      simp [show 0 < n by omega]
    simp only [test]
    exact secondLoop (i := 0) (left := bytes.length) whole (keepRegs hold (by second_kept)) rfl rfl
      rfl
      rfl small can from_ (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
