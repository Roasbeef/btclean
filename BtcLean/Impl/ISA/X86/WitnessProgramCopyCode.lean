import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.WitnessProgramLeaveCode

/-!
  # The copy of the witness script on x86-64

  For a script hash VerifyWitnessProgram takes the last witness item as
  its script. It copies the bytes into a script object in its frame, or
  into a new block if there are more than 28.

  Checked claims:
  * Each part of the copy has the expected registers and stores.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open Program
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp item a q keep : Word} {l i n : Nat}
  {r : Nat → Word} {f : Flags}

/-- The last witness item is measured. A long one needs a block. -/
theorem lastItem (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (count : r 12 = word n) (some : n ≠ 0) (few : n < 2 ^ 32)
    (end_ : r 14 + (r 0 + 18446744073709551592#64) = item) (read : UserSpan p.readable item 16)
    (first : readLE m item 8 = a) (last : readLE m (item + 8#64) 8 = a + word l)
    (small : l ≤ 32768) :
    CheckedArrives p ⟨programEntry + 368, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(32#64, 8), (144#64, 32)]) m heap ∧
      if l ≤ 28 then t.pc = programEntry + 1024 ∧ t.fsBase = fs ∧ t.regs 1 = word l ∧
        t.regs 3 = a + word l ∧ t.regs 15 = a ∧ (∀ j ∈ [4, 5, 12, 13, 14], t.regs j = r j) ∧
        t.mem = heap
      else Calling sp fs (put (put r 3 (a + word l)) 15 a) heap (HeapService.malloc).base
        (programEntry + 643) t ∧ t.regs 7 = word l ∧ readLE heap (sp + 32#64) 8 = word l) := by
  have whole := linked
  have ex := (linkedPiece linked .script).2
  replace linked := (linkedPiece linked .script).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 368 = Piece.script.base + 0 by decide]
  have none : (word n == 0#64) = false := by
    have := Counts.same (n := n) (k := 0) (by omega) (by decide)
    simpa [some] using this
  x86_steps 1 linked ex room [count, none, Bool.not_false, ↓reduceIte]
  refine enterPiece .copy 0 whole (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  have low := read.head 8 (by decide)
  have high := read.at_ 8 8 (by decide)
  x86_steps 1 linked ex room [end_] 5
  x86_steps 1 linked ex room [top, frame, first, last, Counts.distance]
  refine ⟨high, low, aligned_next linked ex (by stack_vector room) fun linked => ?_⟩
  clear high low
  have small32 : ((word l).truncate 32).zeroExtend 64 = word l := Counts.low (by omega)
  have value : (word l).toNat = l := Counts.value (by omega)
  x86_steps 3 linked ex room [top, frame, small32, Counts.low28, value, Counts.distance,
    Counts.inline (show l < 2 ^ 64 by omega)]
  by_cases short : l ≤ 28
  · simp only [short, decide_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, by dsimp only; decide, rfl, rfl, rfl, rfl,
      by simp [put_apply], rfl⟩
    spot_changes
  · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 linked ex room [top, frame, small32]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_,
      ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, by stack_reads⟩
    spot_changes

/-- The block for a long script is there. -/
theorem itemGranted (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (some : r 0 ≠ 0) (at_ : r 0 = q)
    (size : readLE m (sp + 32#64) 8 = word l) (small : l ≤ 32768) :
    CheckedArrives p ⟨programEntry + 643, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 684 ∧ t.fsBase = fs ∧ t.regs 1 = word (l + 29) ∧
      (∀ j, j ≠ 1 → j ≠ 2 → t.regs j = r j) ∧ Changes (spots sp [(144#64, 12)]) m t.mem ∧
      Cells t.mem sp [(144#64, 8, q), (152#64, 4, word l)]) := by
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 643 = Piece.copy.base + 67 by decide]
  have test : (r 0 == 0#64) = false := by simpa using some
  x86_steps 1 linked ex room [frame, size, test, Bool.false_eq_true, ↓reduceIte]
  have low : ((word l).truncate 32).zeroExtend 64 = word l := Counts.low (by omega)
  have big : (!decide ((((word l).truncate 32).zeroExtend 64).toNat <
      ((18446744073709551587#64).truncate 32 |>.zeroExtend 64).toNat)) = false := by
    rw [low, Counts.value (by omega)]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact Nat.lt_of_le_of_lt small (by decide)
  x86_steps 3 linked ex room [frame, size, big, Bool.false_eq_true, ↓reduceIte] 108
  have grown : ((word l + 29#64).truncate 32).zeroExtend 64 = word (l + 29) := by
    rw [show word l + 29#64 = word (l + 29) from Counts.add l 29, Counts.low (by omega)]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, grown,
    fun j one two => by simp [put_apply, one, two], by dsimp only; spot_changes, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  stack_reads
  exact ⟨at_, low⟩

/-- A short script goes into the object itself. -/
theorem itemInline (linked : Linked p m) (frame : r 5 = sp + 720#64) :
    CheckedArrives p ⟨programEntry + 1024, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 684 ∧ t.fsBase = fs ∧ t.regs 0 = sp + 144#64 ∧
      (∀ j, j ≠ 0 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .inline).2
  replace linked := (linkedPiece linked .inline).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1024 = Piece.inline.base + 0 by decide]
  x86_steps 1 linked ex linked [frame]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
    fun j zero => by simp [put_apply, zero], rfl⟩

/-- The size is stored and the byte loop starts. -/
theorem itemStart (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (stop : r 3 = a + word l) (from_ : r 15 = a) (small : l ≤ 32768)
    (cell : readLE m (sp + 56#64) 8 = keep) :
    CheckedArrives p ⟨programEntry + 684, r, f, m, fs⟩ (fun t =>
      t.pc = (if l = 0 then programEntry + 765 else programEntry + 720) ∧ t.fsBase = fs ∧
      (∀ j ∈ [0, 4, 5, 12, 13, 14, 15], t.regs j = r j) ∧
      (l ≠ 0 → t.regs 2 = 0 ∧ t.regs 3 = keep ∧ t.regs 6 = word l) ∧
      t.mem = storeLE 4 m (sp + 172#64) (r 1)) := by
  have whole := linked
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 684 = Piece.copy.base + 108 by decide]
  x86_steps 1 linked ex room [frame, stop, from_]
  x86_steps 1 linked ex room [frame, stop, from_]
  by_cases none : l = 0
  · have test : (a + word l == a) = true := by simp [none, word]
    simp only [test, ↓reduceIte]
    simp only [none, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ => rfl,
      fun h => absurd rfl h, rfl⟩
  · have test : (a + word l == a) = false := Counts.differ a (by omega) (by omega)
    simp only [test, none, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [frame, stop, from_, cell, Counts.distance] 144
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, by simp [put_apply],
      fun _ => ⟨zeroLow, rfl, rfl⟩, rfl⟩

/-- One byte is copied. -/
theorem itemByte (linked : Linked p m) (from_ : r 15 = a) (into : r 0 = q) (at_ : r 2 = word i)
    (size : r 6 = word l) (small : l ≤ 32768) (lt : i < l)
    (read : UserSpan p.readable (a + word i) 1) (write : UserSpan p.writable (q + word i) 1) :
    CheckedArrives p ⟨programEntry + 720, r, f, m, fs⟩ (fun t =>
      t.pc = (if i + 1 = l then programEntry + 737 else programEntry + 720) ∧ t.fsBase = fs ∧
      t.regs 2 = word (i + 1) ∧ (∀ j, j ≠ 1 → j ≠ 2 → t.regs j = r j) ∧
      t.mem = storeLE 1 m (q + word i) (readLE m (a + word i) 1)) := by
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 720 = Piece.copy.base + 144 by decide]
  x86_steps 1 linked ex linked [from_, into, at_, size]
  x86_steps 1 linked ex linked [from_, into, at_, size]
  rw [show word i + 1#64 = word (i + 1) from Counts.add i 1]
  have test : (!word l == word (i + 1)) = !decide (i + 1 = l) := by
    rw [Counts.same (by omega) (by omega)]
    simp [eq_comm]
  by_cases last : i + 1 = l
  · simp only [test, decide_eq_true last, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [last, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, last ▸ rfl,
      fun j one two => by simp [put_apply, one, two], rfl⟩
  · simp only [test, last, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl,
      fun j one two => by simp [put_apply, one, two], rfl⟩

/-- The loop has finished. The object for the script is still inline, so
nothing is released. -/
theorem itemDone (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (value : r 3 = keep) (cell : readLE m (sp + 56#64) 8 = keep)
    (inline : readLE m (sp + 140#64) 4 = 0) :
    CheckedArrives p ⟨programEntry + 737, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 765 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧ t.mem = m) := by
  have whole := linked
  have ex := (linkedPiece linked .move).2
  replace linked := (linkedPiece linked .move).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 737 = Piece.move.base + 0 by decide]
  x86_steps 1 linked ex room [frame, value, inline]
  rw [store_same cell]
  replace linked := (linkedPiece whole .move).1
  simp only [Piece.image] at linked
  x86_steps 1 linked ex room [frame, Bool.false_eq_true, ↓reduceIte] 28
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Witness
