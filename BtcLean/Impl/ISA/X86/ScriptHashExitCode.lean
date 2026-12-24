import BtcLean.Impl.ISA.X86.ScriptHashCopyCode

/-!
  # The exits of VerifyScript on x86-64

  Every exit leaves the bounds of the stack in registers and the bounds of
  the copy in slots of the frame. Then the common exit follows.

  Checked claims:
  * Each exit stores its status word, if it has a new one, and its verdict.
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

variable {p : Permissions} {m : Memory} {fs sp err out stop end_ out' stop' end' : Word}
  {r : Nat → Word} {f : Flags}

/-- The bounds of a stack in the vector at the slot `x`. -/
def Bounds (m : Memory) (sp x out stop end_ : Word) : Prop :=
  readLE m (sp + x) 8 = out ∧ readLE m (sp + (x + 8#64)) 8 = stop ∧
    readLE m (sp + (x + 16#64)) 8 = end_

/-- The registers that all exits keep. -/
def Kept (r : Nat → Word) (t : State) : Prop :=
  t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 15 = r 15

/-- The status pointer is not null. -/
private theorem present (some : err ≠ 0) : (err == 0#64) = false := by simpa using some

/-- The low half of zero. -/
private theorem zeroLow : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide

/-- A false top element after the second call. -/
theorem falseExit (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (r15 : r 15 = err) (some : err ≠ 0)
    (own : UserSpan p.writable err 4) (copy : Bounds m sp 144#64 out' stop' end') :
    CheckedArrives p ⟨verifyEntry + 592, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 645 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = 0 ∧ t.regs 14 = out' ∧
      t.regs 13 = r 13 ∧ t.regs 3 = r 3 ∧
      t.mem = storeLE 8 (storeLE 4 (storeLE 8 m (sp + 56#64) stop') err 2) (sp + 80#64)
        (end' - out')) := by
  have ex := (linkedPiece linked .lock).2
  replace linked := (linkedPiece linked .lock).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 592 = Piece.lock.base + 184 by decide]
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at c1 c2
  x86_steps 1 linked ex room [frame, r15, c0, c1, c2]
  x86_steps 1 linked ex room [frame, r15, c0, c1, c2, present some, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  x86_norm [frame, r15, c0, c1, c2]
  refine ⟨own, (store_next linked ex own fun linked => ?_).2⟩
  x86_steps 1 linked ex room [frame, r15, c0, c1, c2] 237
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, zeroLow,
    rfl, rfl, rfl, rfl⟩

/-- The second call has failed. -/
theorem lockFailed (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (copy : Bounds m sp 144#64 out' stop' end') :
    CheckedArrives p ⟨verifyEntry + 1216, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 645 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 14 = out' ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 3 = r 3 ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 56#64) stop') (sp + 80#64) (end' - out')) := by
  have ex := (linkedPiece linked .copy).2
  replace linked := (linkedPiece linked .copy).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1216 = Piece.copy.base + 0 by decide]
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at c1 c2
  x86_steps 3 linked ex room [frame, c0, c1, c2]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl, rfl⟩

/-- The common exit. There is no witness program to release. -/
theorem commonExit (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (none : readLE m (sp + 176#64) 8 = 0)
    (last : readLE m (sp + 40#64) 8 = end') (r14 : r 14 = out') :
    CheckedArrives p ⟨verifyEntry + 1088, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 645 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 14 = out' ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 3 = r 3 ∧
      t.mem = storeLE 8 m (sp + 80#64) (end' - out')) := by
  have ex := (linkedPiece linked .top).2
  replace linked := (linkedPiece linked .top).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1088 = Piece.top.base + 215 by decide]
  x86_steps 1 linked ex room [frame, none, beq_self_eq_true, ↓reduceIte]
  x86_steps 2 linked ex room [frame, last, r14]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, r14, rfl,
    rfl, rfl, rfl⟩

/-- The bounds of the stack are loaded for the success exit. -/
theorem acceptLoad (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (first : readLE m (sp + 112#64) 8 = out)
    (last : readLE m (sp + 120#64) 8 = stop) :
    CheckedArrives p ⟨verifyEntry + 1021, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1035 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 0 = out ∧ t.regs 2 = stop ∧
      t.regs 12 = r 12 ∧ t.mem = m) := by
  have ex := (linkedPiece linked .top).2
  replace linked := (linkedPiece linked .top).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1021 = Piece.top.base + 148 by decide]
  x86_steps 1 linked ex room [frame, first, last] 162
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl⟩

/-- The success exit clears the status. -/
theorem acceptExit (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (r15 : r 15 = err) (some : err ≠ 0)
    (own : UserSpan p.writable err 4)
    (copy : Bounds (storeLE 4 m err 0#64) sp 144#64 out' stop' end') :
    CheckedArrives p ⟨verifyEntry + 1035, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1088 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 14 = out' ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 0 ∧ t.regs 3 = r 2 ∧
      t.mem = storeLE 8 (storeLE 8 (storeLE 4 m err 0#64) (sp + 56#64) stop')
        (sp + 40#64) end') := by
  have ex := (linkedPiece linked .top).2
  replace linked := (linkedPiece linked .top).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1035 = Piece.top.base + 162 by decide]
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at c1 c2
  x86_steps 1 linked ex room [r15, present some, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  x86_norm [frame, r15]
  refine ⟨own, (store_next linked ex own fun linked => ?_).2⟩
  x86_steps 2 linked ex room [frame, c0, c1, c2] 215
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl, rfl⟩

/-- The witness must be empty for a script hash without a witness program. -/
theorem witnessTest {wit w0 w1 : Word} (linked : Linked p m)
    (room : StackRoom p 67648 768 0 sp) (frame : r 5 = sp + 752#64)
    (had : readLE m (sp + 8#64) 1 = 0) (cell : readLE m (sp + 80#64) 8 = wit)
    (read : UserSpan p.readable wit 16) (first : readLE m wit 8 = w0)
    (last : readLE m (wit + 8#64) 8 = w1) :
    CheckedArrives p ⟨verifyEntry + 1543, r, f, m, fs⟩ (fun t =>
      t.pc = (if w1 = w0 then verifyEntry + 1035 else verifyEntry + 1576) ∧ t.fsBase = fs ∧
      Kept r t ∧ t.regs 0 = r 0 ∧ t.regs 2 = r 2 ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  have ex := (linkedPiece linked .test).2
  replace linked := (linkedPiece linked .test).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1543 = Piece.test.base + 85 by decide]
  have r0 : UserSpan p.readable wit 8 := by simpa using read.field 0 8 (by decide)
  have r8 := read.field 8 8 (by decide)
  have test : (0#64 <<< 56 == BitVec.zeroExtend 64 0#8 <<< 56) = true := by decide
  x86_steps 1 linked ex room [frame, had, test, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases same : w1 = w0
  · have eq : (w1 == w0) = true := by simpa using same
    x86_steps 1 linked ex room [frame, cell, first, last, eq, ↓reduceIte]
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      rfl, rfl⟩
  · have eq : (w1 == w0) = false := by simpa using same
    x86_steps 1 linked ex room [frame, cell, first, last, eq, Bool.false_eq_true, ↓reduceIte]
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      rfl, rfl⟩

/-- A witness that is not expected. -/
theorem witnessExit (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (r15 : r 15 = err) (some : err ≠ 0)
    (own : UserSpan p.writable err 4)
    (copy : Bounds (storeLE 4 m err 42#64) sp 144#64 out' stop' end') :
    CheckedArrives p ⟨verifyEntry + 1576, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1088 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 14 = out' ∧
      t.regs 12 = 0 ∧ t.regs 13 = r 0 ∧ t.regs 3 = r 2 ∧
      t.mem = storeLE 8 (storeLE 8 (storeLE 4 m err 42#64) (sp + 56#64) stop')
        (sp + 40#64) end') := by
  have ex := (linkedPiece linked .test).2
  replace linked := (linkedPiece linked .test).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1576 = Piece.test.base + 118 by decide]
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at c1 c2
  x86_steps 1 linked ex room [r15, present some, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  x86_norm [frame, r15]
  refine ⟨own, (store_next linked ex own fun linked => ?_).2⟩
  x86_steps 3 linked ex room [frame, c0, c1, c2]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl,
    zeroLow, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.ScriptHash
