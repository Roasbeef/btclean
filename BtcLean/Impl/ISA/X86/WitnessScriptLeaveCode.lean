import BtcLean.Impl.ISA.X86.WitnessScriptEnter

/-!
  # The length test and the exit of x86-64 ExecuteWitnessScript

  After the copy the function looks at the length of each element. At the
  end it releases the elements, the outer block and its frame.

  Checked claims:
  * Every part has the expected registers and stores.
  * The function returns the value of R15.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open Execute
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp cur a b out stop err guard back : Word}
  {r g : Nat → Word} {f : Flags} {l n : Nat}

/-- The test starts with the first element. -/
theorem checkStart (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (end_ : r 0 = out + word (24 * n)) (some : n ≠ 0)
    (few : n ≤ 8000512) (version : readLE m (sp + 36#64) 4 = 1)
    (first : readLE m (sp + 16#64) 8 = out)
    (last : readLE m (sp + 40#64) 8 = out + word (24 * n)) :
    CheckedArrives p ⟨executeEntry + 320, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + 374 ∧ t.fsBase = fs ∧ t.regs 13 = out ∧
      (∀ j, j ≠ 2 → j ≠ 13 → t.regs j = r j) ∧
      t.mem = storeLE 8 m (sp + 72#64) (out + word (24 * n))) := by
  have ex := (linkedPiece linked .check).2
  replace linked := (linkedPiece linked .check).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 320 = Piece.check.base + 0 by decide]
  have other : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) ==
    BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = false := by decide
  have test : (out + word (24 * n) == out) = false := Counts.differ out (by omega) (by omega)
  x86_steps 4 linked ex room [frame, end_, version, other, first, last, test, Bool.false_eq_true,
    ↓reduceIte] 54
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n2 n13 => by
    simp [put_apply, n2, n13], rfl⟩

/-- One element is measured. -/
theorem checkRow (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (at_ : r 13 = cur) (read : UserSpan p.readable cur 24)
    (first : readLE m cur 8 = a) (last : readLE m (cur + 8#64) 8 = a + word l) (small : l ≤ 4000000)
    (cell : readLE m (sp + 40#64) 8 = stop) :
    CheckedArrives p ⟨executeEntry + 374, r, f, m, fs⟩ (fun t =>
      t.fsBase = fs ∧ t.mem = m ∧
      if l ≤ 520 then t.pc = executeEntry + (if stop = cur + 24#64 then 760 else 374) ∧
        t.regs 13 = cur + 24#64 ∧ (∀ j, j ≠ 0 → j ≠ 13 → t.regs j = r j)
      else t.pc = executeEntry + 390 ∧ (∀ j, j ≠ 0 → t.regs j = r j)) := by
  have ex := (linkedPiece linked .check).2
  replace linked := (linkedPiece linked .check).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 374 = Piece.check.base + 54 by decide]
  have r0 : UserSpan p.readable cur 8 := by simpa using read.field 0 8 (by decide)
  have r8 := read.field 8 8 (by decide)
  have limit : (520#64 : Word).toNat = 520 := by decide
  x86_steps 1 linked ex room [at_, first, last, Counts.distance, limit,
    Counts.value (show l < 2 ^ 64 by omega)]
  by_cases short : l ≤ 520
  · have test : (decide (l < 520) || word l == 520#64) = true := by
      rw [show (520#64 : Word) = word 520 from rfl, Counts.same (by omega) (by decide)]
      simpa using by omega
    simp only [test, short, ↓reduceIte]
    by_cases ends : stop = cur + 24#64
    · x86_steps 1 linked ex room [frame, at_, cell, ends, beq_self_eq_true, ↓reduceIte] 54
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by dsimp only; decide, rfl,
        fun j n0 n13 => by simp [put_apply, n0, n13]⟩
    · have test : (stop == cur + 24#64) = false := beq_eq_false_iff_ne.mpr ends
      x86_steps 1 linked ex room [frame, at_, cell, test, Bool.false_eq_true, ↓reduceIte] 54
      simp only [ends, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by dsimp only; decide, rfl,
        fun j n0 n13 => by simp [put_apply, n0, n13]⟩
  · have test : (decide (l < 520) || word l == 520#64) = false := by
      rw [show (520#64 : Word) = word 520 from rfl, Counts.same (by omega) (by decide)]
      simpa using by omega
    simp only [test, short, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by dsimp only; decide, fun j n0 => by
      simp [put_apply, n0]⟩

/-- An element is too long. -/
theorem checkFailed (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (at_ : readLE m (sp + 24#64) 8 = err) (some : err ≠ 0)
    (own : UserSpan p.writable err 4) (first : readLE m (sp + 64#64) 8 = out)
    (last : readLE m (sp + 72#64) 8 = stop) :
    CheckedArrives p ⟨executeEntry + 390, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + 413 ∧ t.fsBase = fs ∧ t.regs 12 = stop ∧ t.regs 14 = out ∧
      (∀ j, j ≠ 0 → j ≠ 12 → j ≠ 14 → t.regs j = r j) ∧ t.mem = storeLE 4 m err 5) := by
  have ex := (linkedPiece linked .check).2
  replace linked := (linkedPiece linked .check).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 390 = Piece.check.base + 70 by decide]
  have test : (err == 0#64) = false := by simpa using some
  x86_steps 2 linked ex room [frame, at_, first, last, test, Bool.false_eq_true, ↓reduceIte] 93
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
    fun j n0 n12 n14 => by simp [put_apply, n0, n12, n14], rfl⟩

/-- A failure returns zero. -/
theorem failStart (linked : Linked p m) (last : r 12 = stop) (first : r 14 = out) :
    CheckedArrives p ⟨executeEntry + 413, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + (if stop = out then 461 else 421) ∧ t.fsBase = fs ∧ t.regs 15 = 0 ∧
      (∀ j, j ≠ 15 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .check).2
  replace linked := (linkedPiece linked .check).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 413 = Piece.check.base + 93 by decide]
  by_cases same : stop = out
  · have test : (stop == out) = true := by simpa using same
    x86_steps 1 linked ex linked [last, first, test, ↓reduceIte]
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, zeroLow, fun j n15 => by
      simp [put_apply, n15], rfl⟩
  · have test : (stop == out) = false := by simpa using same
    x86_steps 1 linked ex linked [last, first, test, Bool.false_eq_true, ↓reduceIte]
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, zeroLow, fun j n15 => by
      simp [put_apply, n15], rfl⟩

/-- The release starts with the first element. -/
theorem freeStart (linked : Linked p m) :
    CheckedArrives p ⟨executeEntry + 421, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + 432 ∧ t.fsBase = fs ∧ t.regs 3 = r 14 ∧
      (∀ j, j ≠ 3 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .check).2
  replace linked := (linkedPiece linked .check).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 421 = Piece.check.base + 101 by decide]
  x86_steps 1 linked ex linked [Nat.add_zero] 112
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n3 => by
    simp [put_apply, n3], rfl⟩

/-- One element is released if it has a block. -/
theorem freeRow (linked : Linked p m) (room : StackRoom p 67632 176 0 sp) (top : r 4 = sp)
    (at_ : r 3 = cur) (read : UserSpan p.readable cur 24) (first : readLE m cur 8 = a)
    (last : readLE m (cur + 16#64) 8 = b) :
    CheckedArrives p ⟨executeEntry + 432, r, f, m, fs⟩ (fun t =>
      if a = 0 then t.pc = executeEntry + 452 ∧ t.fsBase = fs ∧
        (∀ j, j ≠ 7 → t.regs j = r j) ∧ t.mem = m
      else Calling sp fs r m (HeapService.delete).base (executeEntry + 452) t ∧
        t.regs 7 = a ∧ t.regs 6 = b - a) := by
  have ex := (linkedPiece linked .check).2
  replace linked := (linkedPiece linked .check).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 432 = Piece.check.base + 112 by decide]
  have r0 : UserSpan p.readable cur 8 := by simpa using read.field 0 8 (by decide)
  have r16 := read.field 16 8 (by decide)
  by_cases null : a = 0#64
  · have test : (a == 0#64) = true := by simpa using null
    x86_steps 1 linked ex room [at_, first, test, ↓reduceIte]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n7 => by
      simp [put_apply, n7], rfl⟩
  · have test : (a == 0#64) = false := by simpa using null
    x86_steps 1 linked ex room [at_, first, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, at_, first, last]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
      rfl⟩

/-- The next element. -/
theorem freeNext (linked : Linked p m) (at_ : r 3 = cur) (last : r 12 = stop) :
    CheckedArrives p ⟨executeEntry + 452, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + (if stop = cur + 24#64 then 461 else 432) ∧
      t.fsBase = fs ∧ t.regs 3 = cur + 24#64 ∧ (∀ j, j ≠ 3 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .check).2
  replace linked := (linkedPiece linked .check).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 452 = Piece.check.base + 132 by decide]
  by_cases same : stop = cur + 24#64
  · have test : (stop == cur + 24#64) = true := by simpa using same
    x86_steps 1 linked ex linked [last, at_, test, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 141
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n3 => by
      simp [put_apply, n3], rfl⟩
  · have test : (stop == cur + 24#64) = false := by simpa using same
    x86_steps 1 linked ex linked [last, at_, test, Bool.not_false, ↓reduceIte] 141
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n3 => by
      simp [put_apply, n3], rfl⟩

/-- The outer block is released if there is one. -/
theorem freeOuter (linked : Linked p m) (room : StackRoom p 67632 176 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 144#64) (first : r 14 = out) (last : readLE m (sp + 80#64) 8 = b) :
    CheckedArrives p ⟨executeEntry + 461, r, f, m, fs⟩ (fun t =>
      if out = 0 then t.pc = executeEntry + 481 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧
        t.mem = m
      else Calling sp fs r m (HeapService.delete).base (executeEntry + 481) t ∧
        t.regs 7 = out ∧ t.regs 6 = b - out) := by
  have ex := (linkedPiece linked .check).2
  replace linked := (linkedPiece linked .check).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 461 = Piece.check.base + 141 by decide]
  by_cases null : out = 0#64
  · have test : (out == 0#64) = true := by simpa using null
    x86_steps 1 linked ex room [first, test, ↓reduceIte]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩
  · have test : (out == 0#64) = false := by simpa using null
    x86_steps 1 linked ex room [first, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, frame, first, last]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
      rfl⟩

/-- The epilogue. -/
theorem executeLeave (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (saved : readLE m (sp + 88#64) 8 = guard)
    (s3 : readLE m (sp + 104#64) 8 = g 3) (s12 : readLE m (sp + 112#64) 8 = g 12)
    (s13 : readLE m (sp + 120#64) 8 = g 13) (s14 : readLE m (sp + 128#64) 8 = g 14)
    (s15 : readLE m (sp + 136#64) 8 = g 15) (s5 : readLE m (sp + 144#64) 8 = g 5)
    (link : readLE m (sp + 152#64) 8 = back) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨executeEntry + 481, r, f, m, fs⟩ (fun t =>
      t.pc = back ∧ t.regs 4 = sp + 160#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs 0 = ((r 15).truncate 32).zeroExtend 64) := by
  have ex := (linkedPiece linked .check).2
  replace linked := (linkedPiece linked .check).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 481 = Piece.check.base + 161 by decide]
  x86_steps 1 linked ex room [frame, saved, canary, BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [frame, BitVec.ofNat_eq_ofNat, BitVec.reduceNeg, BitVec.reduceAdd, BitVec.zero_add,
    BitVec.add_assoc, s3, s12, s13, s14, s15, s5, link, calleeSaved_all]
  refine ⟨room.load _ 8 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide),
    room.load _ 8 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide),
    room.load _ 8 (by decide), user, trivial, trivial, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.Witness
