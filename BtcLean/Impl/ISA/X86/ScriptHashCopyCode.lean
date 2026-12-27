import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.ScriptHashStage

/-!
  # The copy of the script stack on x86-64

  Under the P2SH rule VerifyScript copies the stack that the unlocking
  script has left. This module runs the code around the storage calls.

  Checked claims:
  * Every piece of the copy loop has the expected registers and stores.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked evalEntry)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err flags out v : Word} {r : Nat → Word}
  {f : Flags} {n : Nat}

/-- The test of a call result that is zero. -/
theorem zeroResult : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    0#8)) == 0#64) = true := by decide

/-- The test of a call result that is one. -/
theorem oneResult : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    1#8)) == 0#64) = false := by decide

/-- The first call has failed. -/
theorem firstFailed (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp + 18446744073709551600#64) (value : (r 0).truncate 8 = 0#8) :
    CheckedArrives p ⟨verifyEntry + 324, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 736 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 15 = r 15 ∧ (t.regs 12).truncate 8 = 0#8 ∧ t.mem = m) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 324 = Piece.start.base + 324 by decide]
  x86_steps 1 linked ex room [top, value, zeroResult, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl,
    (lowByte_move _).trans value, rfl⟩

/-- The first call has succeeded. The size of the headers is found. -/
theorem firstPassed (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp + 18446744073709551600#64) (frame : r 5 = sp + 752#64)
    (value : (r 0).truncate 8 = 1#8)
    (word_ : readLE m (sp + 88#64) 4 = flags) (on : flags &&& 1#64 = 1)
    (first : readLE m (sp + 112#64) 8 = out)
    (last : readLE m (sp + 120#64) 8 = out + word (24 * n)) (small : n ≤ 8000512) :
    CheckedArrives p ⟨verifyEntry + 324, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 0 then verifyEntry + 396 else verifyEntry + 1264) ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 752#64 ∧ t.regs 15 = r 15 ∧ t.regs 3 = out ∧
      t.regs 14 = 0 ∧ Changes (spots sp [(24#64, 4), (32#64, 16)]) m t.mem ∧
      Cells t.mem sp [(24#64, 4, 1), (32#64, 8, out + word (24 * n)),
        (40#64, 8, word (24 * n))]) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 324 = Piece.start.base + 324 by decide]
  x86_steps 1 linked ex room [top, value, frame, oneResult, Bool.false_eq_true, ↓reduceIte]
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 flags) &&& 1#64)) = 1#64 := by
    clear * - on
    bv_decide
  have one : (1#64 == 0#64) = false := by decide
  x86_steps 2 linked ex room [frame, word_, low, one, Bool.false_eq_true, ↓reduceIte]
  x86_steps 2 linked ex room [frame, first, last, Counts.distance]
  have test : (word (24 * n) == 0#64) = decide (n = 0) := by
    rw [show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
    simp
  by_cases none : n = 0
  · have same : (out + word (24 * n) == out) = true := by simp [none, word]
    x86_steps 1 linked ex room [same, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; simp only [none, ↓reduceIte]; decide,
      rfl, rfl, frame, rfl, rfl, rfl, by dsimp only; spot_changes, ?_⟩
    simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    exact ⟨by decide, trivial, trivial⟩
  · have other : (out + word (24 * n) == out) = false := Counts.differ out (by omega) (by omega)
    x86_steps 1 linked ex room [other, Bool.not_false, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; simp only [none, ↓reduceIte]; decide,
      rfl, rfl, frame, rfl, rfl, rfl, by dsimp only; spot_changes, ?_⟩
    simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    exact ⟨by decide, trivial, trivial⟩

/-- An empty stack needs no copy. -/
theorem copyEmpty (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (r14 : r 14 = 0) :
    CheckedArrives p ⟨verifyEntry + 396, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 408 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧
      t.mem = storeLE 8 m (sp + 152#64) 0) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 396 = Piece.start.base + 396 by decide]
  x86_steps 2 linked ex room [frame, r14] 408
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩

/-- The request for the outer block of the copy. -/
theorem copyOuter (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 752#64) (size : readLE m (sp + 40#64) 8 = word n)
    (small : n ≤ 57344) :
    CheckedArrives p ⟨verifyEntry + 1264, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m (HeapService.new).base (verifyEntry + 1302) t ∧ t.regs 7 = word n) := by
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1264 = Piece.copy.base + 48 by decide]
  have big : (9223372036854775800#64 : Word).toNat = 9223372036854775800 := by decide
  have fits : decide (9223372036854775800 < n) = false := decide_eq_false (by omega)
  x86_steps 1 linked ex room [top, frame, size, big, Counts.value (show n < 2 ^ 64 by omega), fits,
    Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [top, frame, size]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The outer block is there. -/
theorem copyOpen (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (src : r 3 = out)
    (last : readLE m (sp + 32#64) 8 = out + word n) (pos : 0 < n) (small : n ≤ 57344) :
    CheckedArrives p ⟨verifyEntry + 1302, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1428 ∧ t.fsBase = fs ∧ t.regs 13 = r 0 ∧ t.regs 14 = r 0 ∧
      (∀ j, j ≠ 13 → j ≠ 14 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1302 = Piece.copy.base + 86 by decide]
  have other : (out + word n == out) = false := Counts.differ out pos (by omega)
  x86_steps 2 linked ex room [frame, src, last, other, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
    fun j n13 n14 => by simp [put_apply, n13, n14], rfl⟩

/-- A small count is not negative. -/
private theorem positive {l : Nat} (small : l ≤ 520) :
    decide ((word l).toInt < 0) = false := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega),
    Counts.value (by omega)]
  simp

/-- A cleared register. -/
private theorem zeroLow : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide

/-- The test for more than one byte. -/
private theorem signedOne {l : Nat} (small : l ≤ 520) :
    decide ((word l).toInt ≤ (1#64).toInt) = decide (l ≤ 1) := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega),
    Counts.value (by omega)]
  simp

/-- Stores that fill a header. -/
private theorem header (m : Memory) (dst x y z : Word) : Changes [(dst, 24)] m
    (storeLE 8 (storeLE 8 (storeLE 8 m (dst + 16#64) x) dst y) (dst + 8#64) z) := by
  have : Changes (spots dst [(0#64, 24)]) m
      (storeLE 8 (storeLE 8 (storeLE 8 m (dst + 16#64) x) dst y) (dst + 8#64) z) := by
    spot_changes
  simpa [spots] using this

/-- The next element is measured and its new header is cleared. -/
theorem copyHead (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    {src dst a : Word} {l : Nat} (from_ : r 3 = src) (to_ : r 13 = dst)
    (read : UserSpan p.readable src 24) (write : UserSpan p.writable dst 24)
    (first : readLE m src 8 = a) (last : readLE m (src + 8#64) 8 = a + word l)
    (small : l ≤ 520) :
    CheckedArrives p ⟨verifyEntry + 1428, r, f, m, fs⟩ (fun t =>
      ∃ heap, Changes [(dst, 24)] m heap ∧
      if l = 0 then t.pc = verifyEntry + 1345 ∧ t.fsBase = fs ∧ t.regs 1 = 0 ∧
        t.regs 12 = word l ∧ (∀ j, j ≠ 1 → j ≠ 12 → j < 16 → t.regs j = r j) ∧ t.mem = heap
      else Calling sp fs (put r 12 (word l)) heap (HeapService.new).base (verifyEntry + 1342) t ∧
        t.regs 7 = word l) := by
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1428 = Piece.copy.base + 212 by decide]
  have r0 : UserSpan p.readable src 8 := by simpa using read.field 0 8 (by decide)
  have r8 := read.field 8 8 (by decide)
  have w0 : UserSpan p.writable dst 8 := by simpa using write.field 0 8 (by decide)
  have wide : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have w16 := write.field 16 8 (by decide)
  x86_steps 1 linked ex room [top, from_, to_, first, last, Counts.distance]
  by_cases none : l = 0
  · have same : (a + word l == a) = true := by simp [none, word]
    x86_steps 3 linked ex room [to_, same, Bool.not_true, Bool.false_eq_true, ↓reduceIte] 129
    refine ⟨by dsimp only; decide, _, .refl, _, header m dst 0#64 0#64 0#64, ?_⟩
    refine Eq.mpr (ite_eq_left none) ?_
    exact ⟨by dsimp only; decide, rfl, zeroLow, rfl, fun j n1 n12 lt => by
      simp [put_apply, n1, n12, show j ≠ 18 by omega, show j ≠ 19 by omega], rfl⟩
  · have other : (a + word l == a) = false :=
      Counts.differ a (Nat.pos_of_ne_zero none) (by omega)
    x86_steps 2 linked ex room [to_, other, Bool.not_false, ↓reduceIte]
    x86_steps 1 linked ex room [top, Counts.distance, positive small, Bool.false_eq_true,
      ↓reduceIte]
    x86_steps 1 linked ex room [top]
    refine ⟨by dsimp only [HeapService.base]; decide, _, .refl, _,
      header m dst 0#64 0#64 0#64, ?_⟩
    refine Eq.mpr (ite_eq_right none) ?_
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The new header describes an empty vector in the new block. -/
theorem copyFill (linked : Linked p m) {dst q : Word} {l : Nat} (to_ : r 13 = dst)
    (at_ : r 1 = q) (size : r 12 = word l) (write : UserSpan p.writable dst 24) :
    CheckedArrives p ⟨verifyEntry + 1345, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1366 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 12 → j < 16 → t.regs j = r j) ∧
      Changes [(dst, 24)] m t.mem ∧ readLE t.mem dst 8 = q ∧
      readLE t.mem (dst + 8#64) 8 = q ∧ readLE t.mem (dst + 16#64) 8 = q + word l) := by
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1345 = Piece.copy.base + 129 by decide]
  have wide : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have w16 := write.field 16 8 (by decide)
  x86_steps 2 linked ex linked [to_, at_, size] 150
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n12 lt => by
    simp [put_apply, n12, show j ≠ 16 by omega, show j ≠ 17 by omega], header m dst _ _ _, ?_⟩
  dsimp only
  stack_reads
  exact ⟨trivial, trivial, BitVec.add_comm _ _⟩

/-- The block of the element has been allocated. -/
theorem copyGranted (linked : Linked p m) {dst q : Word} {l : Nat} (to_ : r 13 = dst)
    (at_ : r 0 = q) (size : r 12 = word l) (write : UserSpan p.writable dst 24) :
    CheckedArrives p ⟨verifyEntry + 1342, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1366 ∧ t.fsBase = fs ∧ t.regs 1 = q ∧
      (∀ j, j ≠ 12 → j ≠ 1 → j < 16 → t.regs j = r j) ∧
      Changes [(dst, 24)] m t.mem ∧ readLE t.mem dst 8 = q ∧
      readLE t.mem (dst + 8#64) 8 = q ∧ readLE t.mem (dst + 16#64) 8 = q + word l) := by
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1342 = Piece.copy.base + 126 by decide]
  have wide : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have w16 := write.field 16 8 (by decide)
  x86_steps 2 linked ex linked [to_, at_, size] 150
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n12 n1 lt => by
    simp [put_apply, n12, n1, show j ≠ 16 by omega, show j ≠ 17 by omega], header m dst _ _ _, ?_⟩
  dsimp only
  stack_reads
  exact ⟨trivial, trivial, BitVec.add_comm _ _⟩

/-- The bytes of the element are copied. A single byte needs no call. -/
theorem copyBytes (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    {src q a : Word} {l : Nat} (from_ : r 3 = src) (at_ : r 1 = q)
    (read : UserSpan p.readable src 24) (first : readLE m src 8 = a)
    (last : readLE m (src + 8#64) 8 = a + word l) (small : l ≤ 520)
    (can : UserSpan p.readable a l) (own : UserSpan p.writable q l) :
    CheckedArrives p ⟨verifyEntry + 1366, r, f, m, fs⟩ (fun t =>
      if l ≤ 1 then t.pc = verifyEntry + 1400 ∧ t.fsBase = fs ∧ t.regs 1 = q ∧
        t.regs 12 = word l ∧ (∀ j, j ≠ 0 → j ≠ 6 → j ≠ 12 → t.regs j = r j) ∧
        t.mem = if l = 1 then storeLE 1 m q (readLE m a 1) else m
      else Calling sp fs (put r 12 (word l)) m (HeapService.move).base (verifyEntry + 1397) t ∧
        t.regs 7 = q ∧ t.regs 6 = a ∧ t.regs 2 = word l) := by
  have whole := linked
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1366 = Piece.copy.base + 150 by decide]
  have r0 : UserSpan p.readable src 8 := by simpa using read.field 0 8 (by decide)
  have r8 := read.field 8 8 (by decide)
  x86_steps 1 linked ex room [top, from_, at_, first, last, Counts.distance,
    signedOne small]
  by_cases few : l ≤ 1
  · simp only [few, decide_true, ↓reduceIte]
    refine enterPiece .test 215 whole (by decide) fun code exT => ?_
    simp only [Piece.image] at code exT
    by_cases one : l = 1
    · subst one
      have r0 : UserSpan p.readable a 1 := can
      have w0 : UserSpan p.writable q 1 := own
      x86_steps 1 code exT room [Bool.not_true, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      x86_steps 2 code exT room [at_]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, at_, rfl,
        fun j n0 n6 n12 => by simp [put_apply, n0, n6, n12], rfl⟩
    · obtain rfl : l = 0 := by omega
      have test : (word 0 == 1#64) = false := by decide
      x86_steps 1 code exT room [test, Bool.not_false, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, at_, rfl,
        fun j n0 n6 n12 => by simp [put_apply, n6, n12], rfl⟩
  · simp only [few, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, at_]
    exact ⟨by dsimp only [HeapService.base]; decide, _, .refl,
      ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩

/-- After memmove the start of the block is loaded again. -/
theorem copyMoved (linked : Linked p m) :
    CheckedArrives p ⟨verifyEntry + 1397, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1400 ∧ t.fsBase = fs ∧ t.regs 1 = r 0 ∧
      (∀ j, j ≠ 1 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1397 = Piece.copy.base + 181 by decide]
  x86_block linked 184
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
    fun j n1 => by simp [put_apply, n1], rfl⟩

/-- The header is closed and the loop goes on or ends. -/
theorem copyNext (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) {src dst q stop : Word} {l : Nat} (from_ : r 3 = src)
    (to_ : r 13 = dst) (at_ : r 1 = q) (size : r 12 = word l)
    (write : UserSpan p.writable dst 24)
    (last : readLE (storeLE 8 m (dst + 8#64) (q + word l)) (sp + 32#64) 8 = stop) :
    CheckedArrives p ⟨verifyEntry + 1400, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + (if stop = src + 24#64 then 1637 else 1428) ∧ t.fsBase = fs ∧
      t.regs 3 = src + 24#64 ∧ t.regs 13 = dst + 24#64 ∧
      (∀ j, j ≠ 1 → j ≠ 3 → j ≠ 13 → t.regs j = r j) ∧
      t.mem = storeLE 8 m (dst + 8#64) (q + word l)) := by
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1400 = Piece.copy.base + 184 by decide]
  have w8 := write.field 8 8 (by decide)
  x86_steps 1 linked ex room [frame, from_, to_, at_, size]
  x86_steps 1 linked ex room [frame, last]
  by_cases ends : stop = src + 24#64
  · simp only [ends, beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
      fun j n1 n3 n13 => by simp [put_apply, n1, n3, n13], rfl⟩
  · have test : (stop == src + 24#64) = false := beq_eq_false_iff_ne.mpr ends
    simp only [test, ends, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
      fun j n1 n3 n13 => by simp [put_apply, n1, n3, n13], rfl⟩

/-- The copy gets its header. -/
theorem copyDone (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (outer : r 14 = out) (size : readLE m (sp + 40#64) 8 = v) :
    CheckedArrives p ⟨verifyEntry + 1637, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 408 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 14 → t.regs j = r j) ∧
      Changes (spots sp [(144#64, 24)]) m t.mem ∧ Cells t.mem sp [(144#64, 8, out),
        (152#64, 8, out + v), (160#64, 8, out + v)]) := by
  have ex := (linkedPiece linked .test).2
  replace linked := (linkedPiece linked .test).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1637 = Piece.test.base + 179 by decide]
  x86_steps 4 linked ex room [frame, outer, size]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n0 n14 => by
    simp [put_apply, n0, n14], by dsimp only; spot_changes, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  stack_reads
  exact ⟨trivial, trivial, trivial⟩

end BtcLean.Impl.ISA.X86.ScriptHash
