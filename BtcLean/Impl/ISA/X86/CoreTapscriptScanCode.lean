import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.CoreTapscriptImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.X86.CoreTapscriptPieces
import BtcLean.Impl.ISA.X86.WitnessScriptLeaveCode

/-!
  # The scan for OP_SUCCESS in x86-64 ExecuteWitnessScript

  For signature version 3 the function reads the script one opcode at a
  time with GetScriptOp and tests each opcode with IsOpSuccess. The
  iterator lies at offset 56 of the frame and the opcode at offset 52.

  Checked claims:
  * The machine steps between the calls of the reader and of the test.
  * Each end of the scan stores the status that Core reports.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Witness (Linked executeEntry)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp obj data err w : Word} {r : Nat → Word} {f : Flags}
  {n k : Nat}

/-- The cursor is before the end exactly when fewer bytes are read. -/
private theorem positions (fits : data.toNat + n < 2 ^ 64) (inside : k ≤ n) :
    decide ((data + word k).toNat < (data + word n).toNat) = decide (k < n) := by
  have one : (word k).toNat = k := Counts.value (by omega)
  have two : (word n).toNat = n := Counts.value (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, one, two, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), decide_eq_decide]
  omega

/-- The size of a script in a block. -/
private theorem unbiased (small : n ≤ 4000000) : BitVec.signExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (word (n + 29) + 18446744073709551587#64)))) =
      word n := by
  rw [Counts.unbias, Counts.low (by omega)]
  have top : (word n).toNat = n := Counts.value (by omega)
  have bound : (word n).ult 4000001#64 = true := by simp [BitVec.ult, top]; omega
  generalize word n = x at bound
  bv_decide

/-- The distance of the call of the reader. -/
private theorem toReader : executeEntry + 634#64 + 18446744073709551616#64 - 0#64 =
    executeEntry + 634#64 := by decide

/-- The script ends or its next opcode is read. -/
theorem scanHead (linked : Linked p m) (room : StackRoom p 67632 176 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 144#64) (script : r 14 = obj) (op : r 12 = sp + 52#64)
    (own : Core.Storage m obj data n) (read : UserSpan p.readable obj 32) (small : n ≤ 4000000)
    (inside : k ≤ n) (fits : data.toNat + n < 2 ^ 64) (size : r 6 = readLE m (obj + 28#64) 4)
    (cursor : r 0 = data + word k) :
    CheckedArrives p ⟨executeEntry + 676, r, f, m, fs⟩ (fun t =>
      if k = n then t.pc = executeEntry + 695 ∧ t.fsBase = fs ∧
        (∀ j ∈ [3, 4, 5, 12, 13, 14, 15], t.regs j = r j) ∧ t.mem = m
      else Calling sp fs (put r 3 (sp + 64#64)) m coreAMD64GetOpBase (executeEntry + 634) t ∧
        t.regs 7 = sp + 56#64 ∧ t.regs 2 = sp + 52#64 ∧ t.regs 1 = 0 ∧
        t.regs 6 = data + word n) := by
  have ex := (tapPiece linked .scan).2
  replace linked := (tapPiece linked .scan).1
  simp only [TapPiece.image] at linked ex
  rw [show executeEntry + 676 = TapPiece.scan.base + 102 by decide]
  subst script
  have test := positions fits inside
  rcases own with ⟨field, short, rfl⟩ | ⟨field, ptr⟩
  · have field : readLE m (r 14 + 28#64) 4 = word n := field
    rw [field] at size
    x86_steps 1 linked ex room [top, size, cursor, Counts.low (n := n) (by omega), Counts.low28,
      Counts.value (show n < 2 ^ 64 by omega), Counts.inline (show n < 2 ^ 64 by omega), short,
      decide_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, size, cursor]
    rw [BitVec.add_comm (word n), test]
    by_cases last : k = n
    · subst last
      have test : decide (k < k) = false := by simp
      simp only [test, Bool.not_false, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, by simp [put_apply], rfl⟩
    · have test : decide (k < n) = true := decide_eq_true (by omega)
      simp only [test, last, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      x86_steps 1 linked ex room [top, op, frame]
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
        by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
        rfl, rfl, by simp [put_apply], rfl⟩
  · have field : readLE m (r 14 + 28#64) 4 = word (n + 29) := field
    rw [field] at size
    have r0 : UserSpan p.readable (r 14) 8 := by simpa using read.field 0 8 (by decide)
    x86_steps 1 linked ex room [top, size, cursor, Counts.low (n := n + 29) (by omega),
      Counts.low28, Counts.value (show n + 29 < 2 ^ 64 by omega),
      Counts.inline (show n + 29 < 2 ^ 64 by omega), Counts.biased, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, size, cursor, ptr]
    rw [unbiased small, BitVec.add_comm (word n), test]
    by_cases last : k = n
    · subst last
      have test : decide (k < k) = false := by simp
      simp only [test, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, by simp [put_apply], rfl⟩
    · have test : decide (k < n) = true := decide_eq_true (by omega)
      simp only [test, last, ↓reduceIte]
      x86_steps 1 linked ex room [top, op, frame]
      exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
        by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
        rfl, rfl, by simp [put_apply], rfl⟩

/-- The scan starts at the first byte of the script. -/
theorem scanOpen (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (script : r 14 = obj) (own : Core.Storage m obj data n)
    (read : UserSpan p.readable obj 32) (small : n ≤ 4000000) :
    CheckedArrives p ⟨executeEntry + 574, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + 676 ∧ t.fsBase = fs ∧ t.regs 0 = data + word 0 ∧
      t.regs 6 = readLE m (obj + 28#64) 4 ∧ t.regs 12 = sp + 52#64 ∧
      (∀ j ∈ [3, 4, 5, 13, 14, 15], t.regs j = r j) ∧ t.mem = storeLE 8 m (sp + 56#64) data) := by
  have whole := linked
  have ex := (tapPiece linked .scan).2
  replace linked := (tapPiece linked .scan).1
  simp only [TapPiece.image] at linked ex
  rw [show executeEntry + 574 = TapPiece.scan.base + 0 by decide]
  subst script
  have r0 : UserSpan p.readable (r 14) 8 := by simpa using read.field 0 8 (by decide)
  rcases own with ⟨field, short, rfl⟩ | ⟨field, ptr⟩
  · have field : readLE m (r 14 + 28#64) 4 = word n := field
    x86_steps 1 linked ex room [frame, field, Counts.low (n := n) (by omega), Counts.low28,
      Counts.value (show n < 2 ^ 64 by omega), Counts.inline (show n < 2 ^ 64 by omega), short,
      decide_true, ↓reduceIte]
    refine ⟨read.field 28 4 (by decide), ?_⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 linked ex room [frame] 102
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
      rfl, rfl, by simp [put_apply], rfl⟩
  · have field : readLE m (r 14 + 28#64) 4 = word (n + 29) := field
    x86_steps 1 linked ex room [frame, field, Counts.low (n := n + 29) (by omega),
      Counts.low28, Counts.value (show n + 29 < 2 ^ 64 by omega),
      Counts.inline (show n + 29 < 2 ^ 64 by omega), Counts.biased, Bool.false_eq_true, ↓reduceIte]
    refine ⟨read.field 28 4 (by decide), ?_⟩
    simp only [Bool.not_false, ↓reduceIte]
    refine enterTap .stop 0 whole (by decide) fun code exS => ?_
    simp only [TapPiece.image] at code exS
    x86_steps 1 code exS room [frame, ptr]
    refine enterTap .scan 16 whole (by decide) fun code exS => ?_
    simp only [TapPiece.image] at code exS
    x86_steps 2 code exS room [frame] 102
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
      rfl, rfl, by simp [put_apply], rfl⟩

/-- The reader has returned. A failure ends the scan, otherwise the opcode
is tested. -/
theorem scanRead (linked : Linked p m) (room : StackRoom p 67632 176 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 144#64) (op : r 12 = sp + 52#64) (value : r 0 = 0 ∨ r 0 = 1)
    (status : readLE m (sp + 24#64) 8 = err) (some : err ≠ 0) (own : UserSpan p.writable err 4) :
    CheckedArrives p ⟨executeEntry + 634, r, f, m, fs⟩ (fun t =>
      if r 0 = 0 then t.pc = executeEntry + 416 ∧ t.fsBase = fs ∧ t.regs 15 = 0 ∧
        t.regs 12 = readLE m (sp + 72#64) 8 ∧ t.regs 14 = readLE m (sp + 64#64) 8 ∧
        (∀ j ∈ [3, 4, 5, 13], t.regs j = r j) ∧ t.mem = storeLE 4 m err 15
      else Calling sp fs (put (put r 3 (sp + 64#64)) 15 1) m coreAMD64IsOpSuccessBase
        (executeEntry + 657) t ∧ t.regs 7 = sp + 52#64) := by
  have whole := linked
  have ex := (tapPiece linked .scan).2
  replace linked := (tapPiece linked .scan).1
  simp only [TapPiece.image] at linked ex
  rw [show executeEntry + 634 = TapPiece.scan.base + 60 by decide]
  rcases value with zero | one
  · have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
        (BitVec.truncate 8 0#64))) == 0#64) = true := by decide
    x86_steps 1 linked ex room [top, frame, zero, test, ↓reduceIte]
    refine enterTap .stop 24 whole (by decide) fun code exS => ?_
    simp only [TapPiece.image] at code exS
    have test : (err == 0#64) = false := by simpa using some
    x86_steps 2 code exS room [top, frame, status, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code exS room []
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, Witness.zeroLow, rfl, rfl,
      by simp [put_apply], rfl⟩
  · have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
        (BitVec.truncate 8 1#64))) == 0#64) = false := by decide
    x86_steps 1 linked ex room [top, frame, one, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, frame, op]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- An opcode that is not OP_SUCCESS: the scan goes on with the next one. -/
theorem scanOn (linked : Linked p m) (room : StackRoom p 67632 176 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 144#64) (script : r 14 = obj) (read : UserSpan p.readable obj 32)
    (value : (r 0).truncate 8 = 0) :
    CheckedArrives p ⟨executeEntry + 657, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + 676 ∧ t.fsBase = fs ∧ t.regs 0 = readLE m (sp + 56#64) 8 ∧
      t.regs 6 = readLE m (obj + 28#64) 4 ∧ (∀ j ∈ [3, 4, 5, 12, 13, 14], t.regs j = r j) ∧
      t.mem = m) := by
  have ex := (tapPiece linked .scan).2
  replace linked := (tapPiece linked .scan).1
  simp only [TapPiece.image] at linked ex
  rw [show executeEntry + 657 = TapPiece.scan.base + 83 by decide]
  subst script
  have test : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (r 0)))) == 0#64) = false := by
    have : (r 0).truncate 8 = 0#8 := value
    bv_decide
  x86_steps 1 linked ex room [top, frame, test, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [top, frame] 102
  refine ⟨read.field 28 4 (by decide), room.load 56 8 (by decide), ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, readLE_half ..,
    by simp [put_apply], rfl⟩

/-- OP_SUCCESS ends the scan. -/
theorem scanFound (linked : Linked p m) (room : StackRoom p 67632 176 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 144#64) (value : (r 0).truncate 8 = 1)
    (status : readLE m (sp + 24#64) 8 = err) (some : err ≠ 0) (own : UserSpan p.writable err 4)
    (flags : readLE m (sp + 32#64) 4 = w) :
    CheckedArrives p ⟨executeEntry + 657, r, f, m, fs⟩ (fun t =>
      t.fsBase = fs ∧ t.regs 12 = readLE m (sp + 72#64) 8 ∧ t.regs 14 = readLE m (sp + 64#64) 8 ∧
      (∀ j ∈ [3, 4, 5, 13], t.regs j = r j) ∧
      if w &&& 524288#64 = 0 then t.pc = executeEntry + 416 ∧ (t.regs 15).truncate 8 = 1 ∧
        t.mem = storeLE 4 m err 0
      else t.pc = executeEntry + 413 ∧ t.mem = storeLE 4 m err 35) := by
  have whole := linked
  have ex := (tapPiece linked .scan).2
  replace linked := (tapPiece linked .scan).1
  simp only [TapPiece.image] at linked ex
  rw [show executeEntry + 657 = TapPiece.scan.base + 83 by decide]
  have test : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (r 0)))) == 0#64) = true := by
    have : (r 0).truncate 8 = 1#8 := value
    bv_decide
  x86_steps 1 linked ex room [top, frame, test, ↓reduceIte]
  refine enterTap .stop 56 whole (by decide) fun code exS => ?_
  simp only [TapPiece.image] at code exS
  x86_steps 1 code exS room [top, frame, status, flags]
  have errTest : (err == 0#64) = false := by simpa using some
  by_cases off : w &&& 524288#64 = 0
  · have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (w &&& 524288#64)) == 0#64) = true := by
      rw [off]
      decide
    simp only [test, ↓reduceIte]
    x86_steps 2 code exS room [errTest, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code exS room []
    have low : (BitVec.zeroExtend 64 (BitVec.truncate 32 (r 0))).truncate 8 = 1#8 := by
      have : (r 0).truncate 8 = 1#8 := value
      bv_decide
    have off : w &&& 524288#64 = 0#64 := off
    simp only [off, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, by simp [put_apply],
      by dsimp only; decide, low, rfl⟩
  · have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (w &&& 524288#64)) == 0#64) = false := by
      have : w &&& 524288#64 ≠ 0 := off
      bv_decide
    simp only [test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 code exS room [errTest, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code exS room []
    have off : ¬w &&& 524288#64 = 0#64 := off
    simp only [off, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, by simp [put_apply],
      by dsimp only; decide, rfl⟩

/-- The stack may have at most 1000 elements. -/
theorem scanSize {out : Word} (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (first : readLE m (sp + 16#64) 8 = out)
    (last : readLE m (sp + 40#64) 8 = out + word (24 * n)) (few : n ≤ 8000512)
    (status : readLE m (sp + 24#64) 8 = err) (some : err ≠ 0) (own : UserSpan p.writable err 4) :
    CheckedArrives p ⟨executeEntry + 695, r, f, m, fs⟩ (fun t =>
      t.fsBase = fs ∧ if n ≤ 1000 then
        t.pc = executeEntry + (if n = 0 then 760 else 374) ∧ (n ≠ 0 → t.regs 13 = out) ∧
          (∀ j ∈ [3, 4, 5, 12, 14, 15], t.regs j = r j) ∧ t.mem = m
      else t.pc = executeEntry + 413 ∧ t.regs 12 = readLE m (sp + 72#64) 8 ∧
        t.regs 14 = readLE m (sp + 64#64) 8 ∧ (∀ j ∈ [3, 4, 5, 13, 15], t.regs j = r j) ∧
        t.mem = storeLE 4 m err 7) := by
  have whole := linked
  have ex := (tapPiece linked .scan).2
  replace linked := (tapPiece linked .scan).1
  simp only [TapPiece.image] at linked ex
  rw [show executeEntry + 695 = TapPiece.scan.base + 121 by decide]
  have span : out + word (24 * n) + -out = word (24 * n) := by
    rw [BitVec.add_comm out, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]
  have value : (word (24 * n)).toNat = 24 * n := Counts.value (by omega)
  have below : (decide (24 * n < (24000#64 : Word).toNat) || word (24 * n) == 24000#64) =
      decide (n ≤ 1000) := by
    rw [show (24000#64 : Word) = word 24000 from rfl, Counts.same (by omega) (by decide),
      Counts.value (by decide), Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  x86_steps 1 linked ex room [frame, first, last, span, value, below]
  by_cases fits : n ≤ 1000
  · simp only [fits, decide_true, ↓reduceIte]
    refine Witness.Execute.enterPiece .check 14 whole (by decide) fun code exC => ?_
    simp only [Witness.Execute.Piece.image] at code exC
    by_cases zero : n = 0
    · subst zero
      have same : (out + word (24 * 0) == out) = true := by simp [word]
      x86_steps 1 code exC room [frame, first, last, same, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, by dsimp only; decide, fun no => no.elim,
        by simp [put_apply], rfl⟩
    · have same : (out + word (24 * n) == out) = false := Counts.differ out (by omega) (by omega)
      x86_steps 2 code exC room [frame, first, last, same, Bool.false_eq_true, ↓reduceIte] 54
      simp only [zero, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, by dsimp only; decide, fun _ => rfl,
        by simp [put_apply], rfl⟩
  · simp only [fits, decide_false, Bool.false_eq_true, ↓reduceIte]
    have test : (err == 0#64) = false := by simpa using some
    x86_steps 2 linked ex room [frame, status, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room []
    exact ⟨by dsimp only; decide, _, .refl, rfl, by dsimp only; decide, rfl, rfl,
      by simp [put_apply], rfl⟩

/-- The release after the scan keeps the result in R15. -/
theorem stopStart {stop out : Word} (linked : Linked p m) (last : r 12 = stop)
    (first : r 14 = out) :
    CheckedArrives p ⟨executeEntry + 416, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + (if stop = out then 461 else 421) ∧ t.fsBase = fs ∧
      (∀ j, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (Witness.Execute.linkedPiece linked .check).2
  replace linked := (Witness.Execute.linkedPiece linked .check).1
  simp only [Witness.Execute.Piece.image] at linked ex
  rw [show executeEntry + 416 = Witness.Execute.Piece.check.base + 96 by decide]
  by_cases same : stop = out
  · have test : (stop == out) = true := by simpa using same
    x86_steps 1 linked ex linked [last, first, test, ↓reduceIte]
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩
  · have test : (stop == out) = false := by simpa using same
    x86_steps 1 linked ex linked [last, first, test, Bool.false_eq_true, ↓reduceIte]
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩

end BtcLean.Impl.ISA.X86.CoreTapscript
