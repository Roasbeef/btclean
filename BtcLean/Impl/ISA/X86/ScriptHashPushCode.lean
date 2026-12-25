import BtcLean.Impl.ISA.X86.CorePushOnlyCode
import BtcLean.Impl.ISA.X86.ScriptHashExitCode

/-!
  # The push-only test of VerifyScript on x86-64

  Checked claims:
  * IsPushOnly gets the unlocking script.
  * If the script does more than push data, the script hash is rejected.
  * Otherwise the stack and its copy change places.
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

variable {p : Permissions} {m : Memory} {fs sp sig err out stop end_ out' stop' end' : Word}
  {r : Nat → Word} {f : Flags}

/-- The call of IsPushOnly. -/
theorem pushCall (linked : Linked p m) (room : StackRoom p 67648 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 72#64) 8 = sig) :
    CheckedArrives p ⟨verifyEntry + 2104, r, f, m, fs⟩ (fun t =>
      Calling sp fs r (storeLE 8 m (sp + 16#64) (sp + 176#64)) pushEntry (verifyEntry + 2130)
        t ∧ t.regs 7 = sig) := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2104 = Piece.redeem.base + 0 by decide]
  x86_steps 2 linked ex room [top, frame, cell]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The test of a result whose low byte is one. -/
private theorem lowTrue {x : Word} (value : x.truncate 8 = 1#8) : (BitVec.zeroExtend 64
    (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 x))))) == 0#64) = false := by
  bv_decide

/-- The test of a result whose low byte is zero. -/
private theorem lowFalse {x : Word} (value : x.truncate 8 = 0#8) : (BitVec.zeroExtend 64
    (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 x))))) == 0#64) = true := by
  bv_decide

/-- The result is tested. The bounds of both stacks are in registers. -/
theorem pushReturn (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) {ok : Prop} [Decidable ok]
    (value : (r 0).truncate 8 = if ok then (1 : BitVec 8) else 0)
    (main : Bounds m sp 112#64 out stop end_) (copy : Bounds m sp 144#64 out' stop' end') :
    CheckedArrives p ⟨verifyEntry + 2130, r, f, m, fs⟩ (fun t =>
      t.pc = (if ok then verifyEntry + 2239 else verifyEntry + 2192) ∧ t.fsBase = fs ∧
      Kept r t ∧ t.regs 12 = r 12 ∧ t.regs 14 = out ∧ t.regs 0 = out' ∧ t.regs 6 = stop' ∧
      t.regs 2 = end' ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 40#64) end_) (sp + 56#64) stop) := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2130 = Piece.redeem.base + 26 by decide]
  obtain ⟨a0, a1, a2⟩ := main
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at a1 a2 c1 c2
  x86_steps 2 linked ex room [frame, a0, a1, a2, c0, c1, c2]
  by_cases yes : ok
  · simp only [yes, ↓reduceIte] at value ⊢
    have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (r 0)))))) == 0#64) = false := lowTrue value
    x86_steps 1 linked ex room [test, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  · simp only [yes, ↓reduceIte] at value ⊢
    have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (r 0)))))) == 0#64) = true := lowFalse value
    x86_steps 1 linked ex room [test, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      rfl, rfl, rfl, rfl⟩

/-- The exit if the unlocking script does more than push data. -/
theorem pushExit (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (r15 : r 15 = err) (some : err ≠ 0)
    (own : UserSpan p.writable err 4) (r14 : r 14 = out) (r0 : r 0 = out') (r6 : r 6 = stop')
    (r2 : r 2 = end') (cell : readLE (storeLE 4 m err 25#64) (sp + 56#64) 8 = stop) :
    CheckedArrives p ⟨verifyEntry + 2192, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1088 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 14 = out' ∧
      t.regs 12 = 0 ∧ t.regs 13 = out ∧ t.regs 3 = stop ∧
      t.mem = storeLE 8 (storeLE 8 (storeLE 4 m err 25#64) (sp + 40#64) end')
        (sp + 56#64) stop') := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2192 = Piece.redeem.base + 88 by decide]
  x86_steps 1 linked ex room [r15, present some, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  x86_norm [frame, r15]
  refine ⟨own, (store_next linked ex own fun linked => ?_).2⟩
  x86_steps 3 linked ex room [frame, cell, r14, r0, r6, r2]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl,
    zeroLow, rfl, rfl, rfl⟩

/-- The stack and its copy change places. -/
theorem swapStacks (linked : Linked p m) (room : StackRoom p 67648 768 0 sp)
    (frame : r 5 = sp + 752#64) (r14 : r 14 = out) (r0 : r 0 = out') (r6 : r 6 = stop')
    (r2 : r 2 = end') (first : readLE m (sp + 56#64) 8 = stop)
    (last : readLE m (sp + 40#64) 8 = end_) (some : stop' ≠ out') :
    CheckedArrives p ⟨verifyEntry + 2239, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2304 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 14 = out ∧
      t.regs 12 = r 12 ∧ t.regs 6 = stop' ∧
      Changes (spots sp [(112#64, 24), (144#64, 24)]) m t.mem ∧
      Bounds t.mem sp 112#64 out' stop' end' ∧ Bounds t.mem sp 144#64 out stop end_) := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2239 = Piece.redeem.base + 135 by decide]
  have test : (stop' == out') = false := by simpa using some
  x86_steps 6 linked ex room [frame, first, last, r14, r0, r6, r2]
  x86_steps 1 linked ex room [r6, r0, test, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, r14, rfl,
    r6, by dsimp only; spot_changes, ?_, ?_⟩ <;>
  · simp only [Bounds, BitVec.reduceAdd]
    stack_reads
    exact ⟨trivial, trivial, trivial⟩

end BtcLean.Impl.ISA.X86.ScriptHash
