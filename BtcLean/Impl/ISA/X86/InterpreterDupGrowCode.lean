import BtcLean.Impl.ISA.X86.InterpreterDupPushCode
import BtcLean.Impl.ISA.X86.InterpreterPushGrowCode

/-!
  # DUP on a full stack on x86-64

  Checked claims:
  * The machine steps before and after the growing insertion.
  * An empty temporary vector needs no release.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec stop a : Word} {r : Nat → Word}
  {f : Flags} {n : Nat}

/-- The call of the insertion. -/
private theorem dupInsert (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (cap : r 7 = stop)
    (vecAt : readLE m (sp + 160#64) 8 = vec) :
    CheckedArrives p ⟨evalEntry + 6850, r, f, m, fs⟩ (fun t =>
      Calling sp fs (put r 13 (sp + 736#64)) m growEntry (evalEntry + 6875) t ∧
      t.regs 7 = vec ∧ t.regs 6 = stop ∧ t.regs 2 = sp + 736#64) := by
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 6850 = Piece.dup.base + 194 by decide]
  x86_walk linked ex room [top, frame, vecAt, cap]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩

/-- A full stack grows. -/
theorem dupFull (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = stop) (cap : r 7 = stop)
    (vecAt : readLE m (sp + 160#64) 8 = vec) :
    CheckedArrives p ⟨dupTest n, r, f, m, fs⟩ (fun t =>
      Calling sp fs (put r 13 (sp + 736#64)) m growEntry (evalEntry + 6875) t ∧
      t.regs 7 = vec ∧ t.regs 6 = stop ∧ t.regs 2 = sp + 736#64) := by
  by_cases none : n = 0
  · simp only [dupTest, none, ↓reduceIte]
    refine enterPiece .mid 34 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    x86_steps 1 code ex room [at_, cap, beq_self_eq_true, ↓reduceIte]
    rw [show Piece.mid.base + 18446744073709548803#64 = evalEntry + 6850 by decide]
    exact dupInsert linked room top frame cap vecAt
  · simp only [dupTest, none, ↓reduceIte]
    refine enterPiece .dup 185 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    x86_steps 1 code ex room [at_, cap, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 194
    rw [show Piece.dup.base + 194#64 = evalEntry + 6850 by decide]
    exact dupInsert linked room top frame cap vecAt

/-- The temporary vector is released, if it has a block. -/
theorem dupGrown (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (begin_ : readLE m (sp + 736#64) 8 = a)
    (hold : readLE m (sp + 752#64) 8 = a + word n) (null : n = 0 ↔ a = 0) :
    CheckedArrives p ⟨evalEntry + 6875, r, f, m, fs⟩ (fun t =>
      if n = 0 then t.pc = evalEntry + 638 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.mem = m
      else Calling sp fs (put r 13 a) m (HeapService.delete).base (evalEntry + 6909) t ∧
        t.regs 7 = a ∧ t.regs 6 = word n) := by
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 6875 = Piece.dup.base + 219 by decide]
  by_cases none : n = 0
  · obtain rfl := null.mp none
    x86_steps 1 linked ex room [top, frame, begin_, beq_self_eq_true, ↓reduceIte]
    simp only [none, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl⟩
  · have some : (a == 0#64) = false := by simpa using mt null.mpr none
    x86_steps 2 linked ex room [top, frame, begin_, hold, some, Bool.false_eq_true, ↓reduceIte,
      Counts.span, Counts.distance]
    simp only [none, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
