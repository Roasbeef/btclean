import BtcLean.Impl.ISA.RV64.CoreEvalTests
import BtcLean.Impl.ISA.RV64.CoreScriptHashLockCode
import BtcLean.Impl.ISA.X86.BooleanTest

/-!
  # The test of the top element after the second call on RV64

  After the locking script the top element must be true. The code looks for
  the first byte that is not zero.

  Checked claims:
  * The test agrees with the reference function `castToBool`.
  * An empty stack counts as false.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool castToBool_zero_cons)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word} {out a data : Word}
  {bytes : List UInt8} {i left n : Nat}

/-- Show that a step keeps the registers after the second call. -/
local macro "top_kept" : tactic => `(tactic| simp [VerifyCall.tested, VerifyCall.main,
  VerifyCall.early, VerifyCall.held, VerifyCall.live, put_apply])

/-- A byte is zero exactly if its register is. -/
theorem byteZero (c : UInt8) :
    (BitVec.zeroExtend 64 c.toBitVec == 0#64) = decide (c = 0) := by
  rw [show (decide (c = 0)) = decide (c.toBitVec = 0#8) from
    decide_eq_decide.mpr UInt8.toBitVec_inj.symm]
  generalize c.toBitVec = x
  bv_decide

/-- A byte is the sign byte exactly if its register is. -/
theorem byteSign (c : UInt8) :
    (BitVec.zeroExtend 64 c.toBitVec == 128#64) = decide (c = 0x80) := by
  rw [show (decide (c = 0x80)) = decide (c.toBitVec = 128#8) from
    decide_eq_decide.mpr UInt8.toBitVec_inj.symm]
  generalize c.toBitVec = x
  bv_decide

/-- The search for the first byte that is not zero. -/
private theorem topLoop (linked : Linked p m) (hold : Regs R.tested r) (at_ : r 12 = data)
    (count : r 11 = word bytes.length) (index : r 14 = word i) (same : r 15 = word i)
    (small : bytes.length ≤ 520) (can : Span p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨verifyEntry + 630, r, m⟩ fun t =>
      t.pc = verifyEntry + (if castToBool (bytes.drop i) then 646 else 362) ∧
      Regs R.tested t.regs ∧ t.mem = m := by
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
    refine enterPiece .tests 20 linked (by decide) fun code ex => ?_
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
        exact hyp (keepRegs hold (by top_kept)) at_ count rfl rfl (by omega) (by omega)
      · simp only [Nat.le_of_not_lt last, decide_true, ↓reduceIte]
        rw [List.drop_eq_nil_of_le (by omega)]
        exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by top_kept), rfl⟩
    · simp only [zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      have ends : (word i == word bytes.length + 18446744073709551615#64) =
          decide (bytes.drop (i + 1) = []) := by
        rw [Bool.beq_comm, X86.lastByte lt small, decide_eq_decide, List.drop_eq_nil_iff]
        omega
      rw [X86.castToBool_some zero]
      rv_steps 1 code ex linked [at_, count, index, same, ends]
      by_cases last : bytes.drop (i + 1) = []
      · simp only [last, decide_true, Bool.true_and, ↓reduceIte]
        rv_steps 1 code ex linked [byteSign, bne]
        by_cases sign : bytes[i] = 0x80
        · simp only [sign, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rv_steps 1 code ex linked []
          exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by top_kept), rfl⟩
        · simp only [sign, decide_false, Bool.not_false, ↓reduceIte]
          exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by top_kept), rfl⟩
      · simp only [last, decide_false, Bool.false_and, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte]
        exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by top_kept), rfl⟩

/-- What the Boolean test needs to know about the top of a stack of `n`
elements. -/
def TopFacts (p : Permissions) (m : Memory) (out a : Word) (bytes : List UInt8) (n : Nat) : Prop :=
  0 < n → Span p.readable (out + word (24 * (n - 1))) 24 ∧
    (out + word (24 * (n - 1))).toNat % 8 = 0 ∧
    readLE m (out + word (24 * (n - 1))) 8 = a ∧
    readLE m (out + word (24 * (n - 1)) + 8#64) 8 = a + word bytes.length ∧
    bytes.length ≤ 520 ∧ Span p.readable a bytes.length ∧
    ShaReply.argument m a (word bytes.length) = bytes

/-- The place of the top header, counted from the end of the stack. -/
theorem below_end (some : n ≠ 0) :
    out + (word (24 * n) + 18446744073709551592#64) = out + word (24 * (n - 1)) ∧
    out + (word (24 * n) + 18446744073709551600#64) = out + (word (24 * (n - 1)) + 8#64) := by
  have one : out + word (24 * n) + 18446744073709551592#64 = out + word (24 * (n - 1)) := by
    rw [show 24 * n = 24 * (n - 1) + 24 by omega, ← X86.Counts.add, BitVec.add_assoc,
      BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  refine ⟨(BitVec.add_assoc ..).symm.trans one, ?_⟩
  rw [← BitVec.add_assoc, ← BitVec.add_assoc, ← one, BitVec.add_assoc (out + word (24 * n))]
  exact congrArg (out + word (24 * n) + ·) (by decide)

/-- The top element is tested. -/
theorem topTest (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.tested r)
    (first : readLE m (R.sp + 56#64) 8 = out)
    (last : readLE m (R.sp + 64#64) 8 = out + word (24 * n)) (few : n ≤ 2048)
    (top : TopFacts p m out a bytes n) :
    CheckedArrives p ⟨verifyEntry + 334, r, m⟩ fun t =>
      t.pc = verifyEntry + (if 0 < n ∧ castToBool bytes then 646 else 362) ∧
      Regs R.tested t.regs ∧ t.mem = m := by
  have whole := linked
  have r2 := (mainRegs (headRegs hold)).1
  refine enterPiece .start 334 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  by_cases none : n = 0
  · subst none
    have same : (out == out + word (24 * 0)) = true := by simp [word]
    rv_steps 1 code ex room [r2, first, last, same, ↓reduceIte]
    exact ⟨_, .refl, by simp only [false_and, ↓reduceIte]; decide, keepRegs hold (by top_kept),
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
    exact ⟨_, .refl, by
      dsimp only
      rw [ite_eq_right (fun both => absurd both.2 (by decide))]
      decide, keepRegs hold (by top_kept), rfl⟩
  · simp only [empty, decide_false, Bool.not_false, ↓reduceIte]
    have test : (0 < n ∧ castToBool bytes = true) = (castToBool (bytes.drop 0) = true) := by
      simp [show 0 < n by omega]
    simp only [test]
    exact topLoop (i := 0) (left := bytes.length) whole (keepRegs hold (by top_kept)) rfl rfl rfl
      rfl small can from_ (by omega) (by omega)

/-- After a false top element the status is set and the headers of the copy
are loaded. -/
theorem topFalse {x y z : Word} (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.tested r) (some : R.err ≠ 0) (own : DataAccess p.writable R.err 4)
    (first : readLE m (R.sp + 80#64) 8 = x) (last : readLE m (R.sp + 88#64) 8 = y)
    (stop : readLE m (R.sp + 96#64) 8 = z) :
    CheckedArrives p ⟨verifyEntry + 362, r, m⟩ fun t =>
      t.pc = verifyEntry + 380 ∧ Regs (R.leaving x y z 0) t.regs ∧
      t.mem = storeLE 4 m R.err 2#64 := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r9, r23, r26⟩ := mainRegs (headRegs hold)
  have present : (R.err == 0#64) = false := by simpa using some
  refine enterPiece .start 362 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, r8, first, last, stop, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r8]
  rv_steps 1 code ex room [] 380
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.leaving, VerifyCall.held, VerifyCall.live, put_apply, r3, r4, r24, r8,
      r18, r19, r20, r9, r2, BitVec.sub_eq_add_neg], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
