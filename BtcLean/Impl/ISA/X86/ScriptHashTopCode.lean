import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.ScriptHashCopyCode
import BtcLean.Script.Bool

/-!
  # The test of the top element after the second call on x86-64

  After the locking script the top element must be true. The code looks for
  the first byte that is not zero.

  Checked claims:
  * The test agrees with the reference function `castToBool`.
  * An empty stack counts as false.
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
def testRegs : List Nat := [0, 1, 2, 6, 7, 11]

/-- The test of a zero byte. -/
theorem zeroByte : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    (BitVec.truncate 8 (BitVec.zeroExtend 64 0#8)))) == 0#64) = true := by decide

/-- The test of another byte. -/
theorem someByte {x : BitVec 8} (some : x ≠ 0#8) : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 x)))) == 0#64) = false := by
  bv_decide

/-- Two flags are combined. -/
theorem bothFlags (w : Word) (a b : Bool) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8
      ((w &&& ~~~255#64 ||| if a = true then 1#64 else 0#64) &&&
        (w &&& ~~~255#64 ||| if b = true then 1#64 else 0#64))))) == 0#64) = !(a && b) := by
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> bv_decide

/-- The end of a byte string that starts with a nonzero byte is found by
its length. -/
theorem lastByte {n : Nat} (lt : i < n) (small : n ≤ 520) :
    (word n + 18446744073709551615#64 == word i) = decide (n = i + 1) := by
  have value := Counts.value (n := n) (by omega)
  have value' := Counts.value (n := i) (by omega)
  by_cases last : n = i + 1
  · simp only [last, decide_true, beq_iff_eq]
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  · simp only [last, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro eq
    have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add, value, value', BitVec.toNat_ofNat] at this
    omega

/-- A nonzero byte is false only as a final sign byte. -/
theorem castToBool_some {c : UInt8} {rest : List UInt8} (some : c ≠ 0) :
    castToBool (c :: rest) = !(decide (rest = []) && decide (c = 0x80)) := by
  simp only [castToBool, beq_iff_eq, some, ↓reduceIte]
  cases rest <;> simp

/-- The comparison with the sign byte. -/
theorem signByte (c : UInt8) : (BitVec.zeroExtend 64 c.toBitVec <<< 56 ==
    BitVec.zeroExtend 64 128#8 <<< 56) = decide (c = 0x80) := by
  rw [show (decide (c = 0x80)) = decide (c.toBitVec = 128#8) from
    decide_eq_decide.mpr UInt8.toBitVec_inj.symm]
  generalize c.toBitVec = x
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    bv_decide
  · rintro rfl
    rfl

/-- The search for the first byte that is not zero. -/
private theorem topLoop (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (at_ : r 7 = data) (count : r 6 = word bytes.length)
    (index : r 0 = word i) (same : r 2 = word i) (hold : r 11 = keep)
    (cell : readLE m (sp + 56#64) 8 = keep) (small : bytes.length ≤ 520)
    (can : UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨verifyEntry + 911, r, f, m, fs⟩ (fun t =>
      t.pc = (if castToBool (bytes.drop i) then verifyEntry + 950 else verifyEntry + 592) ∧
      t.fsBase = fs ∧ (∀ j, j ∉ testRegs → t.regs j = r j) ∧ t.mem = m) := by
  induction left generalizing i r f with
  | zero => omega
  | succ left hyp =>
    have lt : i < bytes.length := by omega
    have code := linkedPiece linked .top
    simp only [Piece.image] at code
    obtain ⟨code, ex⟩ := code
    have byte := slice_byte from_ lt
    have load : UserSpan p.readable (data + word i) 1 := can.field i 1 (by omega)
    rw [show verifyEntry + 911 = Piece.top.base + 38 by decide, List.drop_eq_getElem_cons lt]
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
          (r := put (put (put r 1 _) 0 _) 2 _) (f := _) frame at_ count rfl rfl hold
          (by omega) (by omega)
        exact ⟨by dsimp only; decide, t, path, pc, tls, fun j other => (regs j other).trans (by
          simp only [testRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [put_apply, other]), same⟩
      · simp only [last, decide_false, Bool.not_false, ↓reduceIte]
        rw [List.drop_eq_nil_of_le (by omega)]
        exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j other => by
          simp only [testRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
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
      rw [castToBool_some zero, rest, Bool.not_not]
      refine ⟨?_, _, .refl, ?_, rfl, fun j other => by
          simp only [testRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [put_apply, other], rfl⟩
      · dsimp only
        split <;> decide
      · dsimp only
        generalize (decide (bytes.drop (i + 1) = []) && decide (bytes[i] = 0x80)) = b
        cases b <;> decide

/-- The top element is tested. -/
theorem topTest {out a : Word} {n : Nat} (linked : Linked p m)
    (room : StackRoom p 68560 768 0 sp) (frame : r 5 = sp + 752#64) (first : r 13 = out)
    (last : r 3 = out + word (24 * n)) (few : n ≤ 2048)
    (cell : readLE m (sp + 56#64) 8 = keep)
    (top : 0 < n → UserSpan p.readable (out + word (24 * (n - 1))) 24 ∧
      readLE m (out + word (24 * (n - 1))) 8 = a ∧
      readLE m (out + word (24 * (n - 1)) + 8#64) 8 = a + word bytes.length ∧
      bytes.length ≤ 520 ∧ UserSpan p.readable a bytes.length ∧
      ShaReply.argument m a (word bytes.length) = bytes) :
    CheckedArrives p ⟨verifyEntry + 550, r, f, m, fs⟩ (fun t =>
      t.pc = (if 0 < n ∧ castToBool bytes then verifyEntry + 950 else verifyEntry + 592) ∧
      t.fsBase = fs ∧ (∀ j, j ∉ testRegs → t.regs j = r j) ∧ t.mem = m) := by
  have whole := linked
  have ex := (linkedPiece linked .lock).2
  replace linked := (linkedPiece linked .lock).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 550 = Piece.lock.base + 142 by decide]
  by_cases none : n = 0
  · subst none
    have same : (out == out + word (24 * 0)) = true := by simp [word]
    x86_steps 1 linked ex room [frame, first, last, same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by
      dsimp only
      simp only [false_and, ↓reduceIte]
      decide, rfl, fun j _ => rfl, rfl⟩
  obtain ⟨read, head, stop, small, can, from_⟩ := top (by omega)
  have other : (out == out + word (24 * n)) = false := by
    have := Counts.differ out (n := 24 * n) (by omega) (by omega)
    rwa [Bool.beq_comm] at this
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
        simp only [testRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
        simp [put_apply, other], rfl⟩
  · simp only [empty, decide_false, Bool.not_false, ↓reduceIte]
    obtain ⟨-, t, path, pc, tls, regs, same⟩ := topLoop (i := 0) (left := bytes.length)
      (r := put (put (put (put (put (put r 7 _) 6 _) 2 _) 0 _) 11 _) 6 _) (f := _) whole room
      frame rfl rfl rfl rfl rfl cell small can from_ (by omega) (by omega)
    refine ⟨by dsimp only; decide, t, path, ?_, tls, fun j other => (regs j other).trans (by
        simp only [testRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
        simp [put_apply, other]), same⟩
    simpa [show 0 < n by omega] using pc

end BtcLean.Impl.ISA.X86.ScriptHash
