import BtcLean.Impl.ISA.X86.ScriptHashTopCode

/-!
  # The second Boolean test in VerifyScript on x86-64

  After the redeem script VerifyScript tests the top element once more. The
  code is a copy of the first test with other registers.

  Checked claims:
  * The test is true exactly if there is a top element and the reference
    reads it as true.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open BtcLean.Script (castToBool castToBool_zero_cons)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp data keep : Word} {bytes : List UInt8}
  {i left : Nat} {r : Nat → Word} {f : Flags}

/-- The registers that the test uses. -/
def secondRegs : List Nat := [0, 1, 2, 6, 7, 10]

/-- The search for the first byte that is not zero. -/
private theorem secondLoop (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (at_ : r 7 = data) (count : r 2 = word bytes.length)
    (index : r 0 = word i) (same : r 6 = word i) (hold : r 10 = keep)
    (cell : readLE m (sp + 56#64) 8 = keep) (small : bytes.length ≤ 520)
    (can : UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨verifyEntry + 2731, r, f, m, fs⟩ (fun t =>
      t.pc = (if castToBool (bytes.drop i) then verifyEntry + 2760 else verifyEntry + 2843) ∧
      t.fsBase = fs ∧ (∀ j, j ∉ secondRegs → t.regs j = r j) ∧ t.mem = m) := by
  induction left generalizing i r f with
  | zero => omega
  | succ left hyp =>
    have lt : i < bytes.length := by omega
    have code := linkedPiece linked .verdict
    simp only [Piece.image] at code
    obtain ⟨code, ex⟩ := code
    have byte := slice_byte from_ lt
    have load : UserSpan p.readable (data + word i) 1 := can.field i 1 (by omega)
    rw [show verifyEntry + 2731 = Piece.verdict.base + 59 by decide, List.drop_eq_getElem_cons lt]
    by_cases zero : bytes[i] = 0
    · have none : m (data + word i) = 0#8 := byte.trans (by rw [zero]; rfl)
      rw [zero, castToBool_zero_cons]
      x86_steps 1 code ex room [frame, at_, count, index, same, hold, Btcd.RiscV.readByte, none,
        zeroByte, ↓reduceIte]
      have next : BitVec.zeroExtend 64 (BitVec.truncate 32 (word i + 1#64)) = word (i + 1) := by
        rw [show (1#64 : Word) = word 1 from rfl, Counts.add,
          Counts.low (n := i + 1) (by omega)]
      x86_steps 1 code ex room [frame, at_, count, index, same, hold, next,
        Counts.value (show i + 1 < 2 ^ 64 by omega),
        Counts.value (show bytes.length < 2 ^ 64 by omega)]
      by_cases last : i + 1 < bytes.length
      · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨-, t, path, pc, tls, regs, same⟩ := hyp (i := i + 1)
          (r := put (put (put r 1 _) 0 _) 6 _) (f := _) frame at_ count rfl rfl hold
          (by omega) (by omega)
        exact ⟨by dsimp only; decide, t, path, pc, tls, fun j other => (regs j other).trans (by
          simp only [secondRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [put_apply, other]), same⟩
      · simp only [last, decide_false, Bool.not_false, ↓reduceIte]
        rw [List.drop_eq_nil_of_le (by omega)]
        x86_steps 1 code ex room [frame, hold, store_same cell] 171
        exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j other => by
          simp only [secondRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [put_apply, other], rfl⟩
    · have some : bytes[i].toBitVec ≠ 0#8 := fun eq => zero (UInt8.toBitVec_inj.mp eq)
      x86_steps 1 code ex room [frame, at_, count, index, same, hold, Btcd.RiscV.readByte, byte,
        someByte some, Bool.false_eq_true, ↓reduceIte]
      x86_steps 1 code ex room [frame, at_, count, index, same, hold, store_same cell]
      x86_steps 1 code ex room [frame, at_, count, index, same, hold, bothFlags,
        lastByte lt small, signByte]
      have rest : decide (bytes.length = i + 1) = decide (bytes.drop (i + 1) = []) := by
        rw [decide_eq_decide, List.drop_eq_nil_iff]
        omega
      rw [castToBool_some zero, rest]
      by_cases last : bytes.drop (i + 1) = []
      · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.true_and]
        x86_steps 1 code ex room [signByte]
        refine ⟨?_, _, .refl, ?_, rfl, fun j other => by
            simp only [secondRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
            simp [put_apply, other], rfl⟩
        · dsimp only
          split <;> decide
        · dsimp only
          cases decide (bytes[i] = 0x80) <;> decide
      · simp only [last, decide_false, Bool.not_false, ↓reduceIte, Bool.false_and]
        exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j other => by
          simp only [secondRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [put_apply, other], rfl⟩

/-- The top element is tested. -/
theorem secondTest {out a : Word} {n : Nat} (linked : Linked p m)
    (room : StackRoom p 68560 768 0 sp) (frame : r 5 = sp + 752#64) (first : r 13 = out)
    (last : r 3 = out + word (24 * n)) (few : n ≤ 8000512)
    (cell : readLE m (sp + 56#64) 8 = keep)
    (top : 0 < n → UserSpan p.readable (out + word (24 * (n - 1))) 24 ∧
      readLE m (out + word (24 * (n - 1))) 8 = a ∧
      readLE m (out + word (24 * (n - 1)) + 8#64) 8 = a + word bytes.length ∧
      bytes.length ≤ 520 ∧ UserSpan p.readable a bytes.length ∧
      ShaReply.argument m a (word bytes.length) = bytes) :
    CheckedArrives p ⟨verifyEntry + 2672, r, f, m, fs⟩ (fun t =>
      t.pc = (if 0 < n ∧ castToBool bytes then verifyEntry + 2760 else verifyEntry + 2843) ∧
      t.fsBase = fs ∧ (∀ j, j ∉ secondRegs → t.regs j = r j) ∧ t.mem = m) := by
  have whole := linked
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2672 = Piece.verdict.base + 0 by decide]
  by_cases none : n = 0
  · subst none
    have same : (out + word (24 * 0) == out) = true := by simp [word]
    x86_steps 1 linked ex room [frame, first, last, same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by
      dsimp only
      simp only [false_and, ↓reduceIte]
      decide, rfl, fun j _ => rfl, rfl⟩
  obtain ⟨read, head, stop, small, can, from_⟩ := top (by omega)
  have other : (out + word (24 * n) == out) = false :=
    Counts.differ out (n := 24 * n) (by omega) (by omega)
  have below : out + word (24 * n) + 18446744073709551592#64 = out + word (24 * (n - 1)) := by
    rw [show 24 * n = 24 * (n - 1) + 24 by omega, ← Counts.add, BitVec.add_assoc,
      BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  have below' : out + word (24 * n) + 18446744073709551600#64 =
      out + (word (24 * (n - 1)) + 8#64) := by
    rw [← BitVec.add_assoc, ← below, BitVec.add_assoc (out + word (24 * n))]
    exact congrArg (out + word (24 * n) + ·) (by decide)
  have r0 : UserSpan p.readable (out + word (24 * (n - 1))) 8 := by
    simpa using read.field 0 8 (by decide)
  have r8 := read.field 8 8 (by decide)
  rw [BitVec.add_assoc] at stop r8
  have different : (a + word bytes.length == a) = decide (bytes.length = 0) := by
    by_cases empty : bytes.length = 0
    · simp [empty, word]
    · rw [Counts.differ a (by omega) (by omega), decide_eq_false empty]
  x86_steps 1 linked ex room [frame, first, last, other, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, first, last, below, below', head, stop, cell,
    Counts.distance, different]
  by_cases empty : bytes.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp empty
    simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [] 184
    exact ⟨by dsimp only; decide, _, .refl, by
      dsimp only
      rw [ite_eq_right (fun both => both.2)]
      decide, rfl, fun j other => by
        simp only [secondRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
        simp [put_apply, other], rfl⟩
  · simp only [empty, decide_false, Bool.not_false, ↓reduceIte]
    obtain ⟨-, t, path, pc, tls, regs, same⟩ := secondLoop (i := 0) (left := bytes.length)
      (r := put (put (put (put (put (put r 7 _) 2 _) 6 _) 0 _) 10 _) 2 _) (f := _) whole room
      frame rfl rfl rfl rfl rfl cell small can from_ (by omega) (by omega)
    refine ⟨by dsimp only; decide, t, path, ?_, tls, fun j other => (regs j other).trans (by
        simp only [secondRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
        simp [put_apply, other]), same⟩
    simpa [show 0 < n by omega] using pc

end BtcLean.Impl.ISA.X86.ScriptHash
