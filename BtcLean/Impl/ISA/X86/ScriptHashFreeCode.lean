import BtcLean.Impl.ISA.X86.ScriptHashCopyCode

/-!
  # The release code of VerifyScript on x86-64

  At the end VerifyScript releases the copy of the stack and then the stack.
  In each it releases the elements first and then the outer block.

  Checked claims:
  * Each element with a block is released with its capacity.
  * The function returns its verdict and restores its caller's registers.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp out stop cur a b : Word}
  {r : Nat → Word} {f : Flags}

/-- The release of the copy starts. -/
theorem freeCopyStart (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 56#64) 8 = stop) (r14 : r 14 = out) :
    CheckedArrives p ⟨verifyEntry + 645, r, f, m, fs⟩ (fun t =>
      t.pc = (if stop = out then verifyEntry + 705 else verifyEntry + 672) ∧ t.fsBase = fs ∧
      t.regs 15 = out ∧ (∀ j, j ≠ 0 → j ≠ 15 → t.regs j = r j) ∧
      t.mem = if stop = out then m else storeLE 8 m (sp + 88#64) stop) := by
  have ex := (linkedPiece linked .free).2
  replace linked := (linkedPiece linked .free).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 645 = Piece.free.base + 0 by decide]
  by_cases same : stop = out
  · have test : (stop == out) = true := by simpa using same
    x86_steps 1 linked ex room [frame, cell, r14, test, ↓reduceIte]
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n0 n15 => by
      simp [put_apply, n15], rfl⟩
  · have test : (stop == out) = false := by simpa using same
    x86_steps 1 linked ex room [frame, cell, r14, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [frame, cell, r14] 26
    x86_steps 1 linked ex room [] 27
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n0 n15 => by
      simp [put_apply, n0, n15], rfl⟩

/-- One element of the copy is released if it has a block. -/
theorem freeCopyRow (linked : Linked p m) (room : StackRoom p 67648 768 0 sp) (top : r 4 = sp)
    (at_ : r 15 = cur) (read : UserSpan p.readable cur 24) (first : readLE m cur 8 = a)
    (last : readLE m (cur + 16#64) 8 = b) :
    CheckedArrives p ⟨verifyEntry + 672, r, f, m, fs⟩ (fun t =>
      if a = 0 then t.pc = verifyEntry + 692 ∧ t.fsBase = fs ∧
        (∀ j, j ≠ 7 → t.regs j = r j) ∧ t.mem = m
      else Calling sp fs r m (HeapService.delete).base (verifyEntry + 692) t ∧
        t.regs 7 = a ∧ t.regs 6 = b - a) := by
  have ex := (linkedPiece linked .free).2
  replace linked := (linkedPiece linked .free).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 672 = Piece.free.base + 27 by decide]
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

/-- The next element of the copy. -/
theorem freeCopyNext (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (at_ : r 15 = cur) (cell : readLE m (sp + 88#64) 8 = stop) :
    CheckedArrives p ⟨verifyEntry + 692, r, f, m, fs⟩ (fun t =>
      t.pc = (if stop = cur + 24#64 then verifyEntry + 705 else verifyEntry + 672) ∧
      t.fsBase = fs ∧ t.regs 15 = cur + 24#64 ∧ (∀ j, j ≠ 15 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .free).2
  replace linked := (linkedPiece linked .free).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 692 = Piece.free.base + 47 by decide]
  by_cases same : stop = cur + 24#64
  · have test : (stop == cur + 24#64) = true := by simpa using same
    x86_steps 1 linked ex room [frame, cell, at_, test, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 60
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n15 => by
      simp [put_apply, n15], rfl⟩
  · have test : (stop == cur + 24#64) = false := by simpa using same
    x86_steps 1 linked ex room [frame, cell, at_, test, Bool.not_false, ↓reduceIte] 60
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n15 => by
      simp [put_apply, n15], rfl⟩

/-- The outer block of the copy is released if there is one. -/
theorem freeCopyOuter (linked : Linked p m) (room : StackRoom p 67648 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (r14 : r 14 = out) (size : readLE m (sp + 80#64) 8 = b) :
    CheckedArrives p ⟨verifyEntry + 705, r, f, m, fs⟩ (fun t =>
      if out = 0 then t.pc = verifyEntry + 750 ∧ t.fsBase = fs ∧
        (∀ j, t.regs j = r j) ∧ t.mem = m
      else Calling sp fs r m (HeapService.delete).base (verifyEntry + 725) t ∧
        t.regs 7 = out ∧ t.regs 6 = b) := by
  have ex := (linkedPiece linked .free).2
  replace linked := (linkedPiece linked .free).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 705 = Piece.free.base + 60 by decide]
  by_cases null : out = 0#64
  · have test : (out == 0#64) = true := by simpa using null
    x86_steps 1 linked ex room [r14, test, ↓reduceIte]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩
  · have test : (out == 0#64) = false := by simpa using null
    x86_steps 1 linked ex room [r14, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, frame, r14, size]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
      rfl⟩

/-- The copy is gone. -/
theorem freeCopyDone (linked : Linked p m) :
    CheckedArrives p ⟨verifyEntry + 725, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 750 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .free).2
  replace linked := (linkedPiece linked .free).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 725 = Piece.free.base + 80 by decide]
  x86_steps 1 linked ex linked []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩

/-- Without a copy the bounds of the stack are loaded. -/
theorem freeLoad (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (first : readLE m (sp + 112#64) 8 = out)
    (last : readLE m (sp + 120#64) 8 = stop) :
    CheckedArrives p ⟨verifyEntry + 736, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 750 ∧ t.fsBase = fs ∧ t.regs 3 = stop ∧ t.regs 13 = out ∧
      (∀ j, j ≠ 3 → j ≠ 13 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .free).2
  replace linked := (linkedPiece linked .free).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 736 = Piece.free.base + 91 by decide]
  x86_steps 1 linked ex room [frame, first, last] 105
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, fun j n3 n13 => by
    simp [put_apply, n3, n13], rfl⟩

/-- The release of the stack starts. -/
theorem freeStart (linked : Linked p m) (r13 : r 13 = out) (r3 : r 3 = stop) :
    CheckedArrives p ⟨verifyEntry + 750, r, f, m, fs⟩ (fun t =>
      t.pc = (if out = stop then verifyEntry + 813 else verifyEntry + 768) ∧ t.fsBase = fs ∧
      t.regs 14 = out ∧ (∀ j, j ≠ 14 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .free).2
  replace linked := (linkedPiece linked .free).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 750 = Piece.free.base + 105 by decide]
  by_cases same : out = stop
  · have test : (out == stop) = true := by simpa using same
    x86_steps 1 linked ex linked [r13, r3, test, ↓reduceIte]
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n14 => by
      simp [put_apply, n14], rfl⟩
  · have test : (out == stop) = false := by simpa using same
    x86_steps 1 linked ex linked [r13, r3, test, Bool.false_eq_true, ↓reduceIte] 113
    x86_steps 1 linked ex linked [] 123
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n14 => by
      simp [put_apply, n14], rfl⟩

end BtcLean.Impl.ISA.X86.ScriptHash
