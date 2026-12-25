import BtcLean.Impl.ISA.X86.NestedCode
import BtcLean.Impl.ISA.X86.WitnessBranchCode

/-!
  # The run of a nested witness program on x86-64

  After the comparison VerifyScript releases the expected script. On a match
  it calls VerifyWitnessProgram, and keeps one element of the stack after
  success.

  Checked claims:
  * A mismatch sets the reference status.
  * The arguments of VerifyWitnessProgram are in place, with the flag for a
    nested program.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err d wit checker flags version vec out size : Word}
  {l n cap : Nat} {r : Nat → Word} {f : Flags}

/-- The size field of a script object with `n` bytes. The capacity `cap` is zero
for an inline script. -/
def FieldSize (size : Word) (n cap : Nat) : Prop :=
  (size = word n ∧ n ≤ 28 ∧ cap = 0) ∨ (size = word (n + 29) ∧ cap ≠ 0)

/-- The size field of the expected script is at most 28 for an inline one. -/
private theorem fieldTest (kind : FieldSize size n cap) (small : n ≤ 100000) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 size) = size ∧
      (decide (size.toNat < (28#64).toNat) || size == 28#64) = decide (cap = 0) := by
  rcases kind with ⟨rfl, short, rfl⟩ | ⟨rfl, long⟩
  · exact ⟨Counts.low (by omega), by
      rw [Counts.value (by omega), Counts.inline (by omega), decide_eq_true short]
      rfl⟩
  · refine ⟨Counts.low (by omega), ?_⟩
    rw [Counts.value (by omega), Counts.inline (by omega), decide_eq_false long]
    exact decide_eq_false (by omega)

/-- The size of the expected script is tested after a match. -/
theorem matchedSize (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 300#64) 4 = size)
    (kind : FieldSize size n cap) (small : n ≤ 100000) :
    CheckedArrives p ⟨verifyEntry + 3339, r, f, m, fs⟩ (fun t =>
      t.pc = (if cap = 0 then verifyEntry + 3352 else verifyEntry + 3768) ∧ t.fsBase = fs ∧
      NestedKept r t ∧ t.mem = m) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3339 = NestedPiece.nested.base + 386 by decide]
  obtain ⟨low, test⟩ := fieldTest kind small
  x86_steps 1 linked ex room [frame, cell, low, Counts.low28, test]
  by_cases le : cap = 0
  · simp only [le, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ => rfl, rfl⟩
  · simp only [le, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ => rfl, rfl⟩

/-- Its block goes back. -/
theorem matchedFree (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (block : readLE m (sp + 272#64) 8 = d) :
    CheckedArrives p ⟨verifyEntry + 3768, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m (HeapService.free).base (verifyEntry + 3780) t ∧ t.regs 7 = d) := by
  have ex := (linkedNested linked .outside).2
  replace linked := (linkedNested linked .outside).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3768 = NestedPiece.outside.base + 218 by decide]
  x86_steps 1 linked ex room [top, frame, block]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The two ways join. -/
theorem matchedJoin (linked : Linked p m) :
    CheckedArrives p ⟨verifyEntry + 3780, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 3352 ∧ t.fsBase = fs ∧ NestedKept r t ∧ t.mem = m) := by
  have ex := (linkedNested linked .outside).2
  replace linked := (linkedNested linked .outside).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3780 = NestedPiece.outside.base + 230 by decide]
  x86_steps 1 linked ex linked []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ => rfl, rfl⟩

/-- The size of the expected script is tested after a mismatch. -/
theorem otherSize (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 300#64) 4 = size)
    (kind : FieldSize size n cap) (small : n ≤ 100000) :
    CheckedArrives p ⟨verifyEntry + 3655, r, f, m, fs⟩ (fun t =>
      t.pc = (if cap = 0 then verifyEntry + 3676 else verifyEntry + 3664) ∧ t.fsBase = fs ∧
      NestedKept r t ∧ t.mem = m) := by
  have ex := (linkedNested linked .outside).2
  replace linked := (linkedNested linked .outside).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3655 = NestedPiece.outside.base + 105 by decide]
  obtain ⟨low, test⟩ := fieldTest kind small
  x86_steps 1 linked ex room [frame, cell, low, Counts.low28, test]
  by_cases le : cap = 0
  · simp only [le, decide_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ => rfl, rfl⟩
  · simp only [le, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ => rfl, rfl⟩

/-- Its block goes back. -/
theorem otherFree (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (block : readLE m (sp + 272#64) 8 = d) :
    CheckedArrives p ⟨verifyEntry + 3664, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m (HeapService.free).base (verifyEntry + 3676) t ∧ t.regs 7 = d) := by
  have ex := (linkedNested linked .outside).2
  replace linked := (linkedNested linked .outside).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3664 = NestedPiece.outside.base + 114 by decide]
  x86_steps 1 linked ex room [top, frame, block]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The status of a mismatch. -/
theorem otherStatus (linked : Linked p m) (r15 : r 15 = err) (some : err ≠ 0)
    (own : UserSpan p.writable err 4) :
    CheckedArrives p ⟨verifyEntry + 3676, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2855 ∧ t.fsBase = fs ∧ NestedKept r t ∧
      t.mem = storeLE 4 m err 41#64) := by
  have ex := (linkedNested linked .outside).2
  replace linked := (linkedNested linked .outside).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3676 = NestedPiece.outside.base + 126 by decide]
  x86_steps 1 linked ex linked [r15, present some, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  x86_norm [r15]
  refine ⟨own, (store_next linked ex own fun linked => ?_).2⟩
  x86_steps 1 linked ex linked []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ => rfl, rfl⟩

/-- VerifyWitnessProgram is called with the flag for a nested program. -/
theorem nestedCall (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (r15 : r 15 = err)
    (cells : Cells m sp [(64#64, 8, checker), (88#64, 4, flags), (16#64, 8, sp + 176#64),
      (80#64, 8, wit), (108#64, 4, version)]) :
    CheckedArrives p ⟨verifyEntry + 3352, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(18446744073709551600#64, 16)]) m heap ∧
      (readLE heap (sp + 18446744073709551600#64) 4).truncate 8 = 1#8 ∧
      Calling (sp + 18446744073709551600#64) fs r heap
        Witness.programEntry (verifyEntry + 3397) t ∧ t.regs 7 = wit ∧
      t.regs 6 = (version.truncate 32).zeroExtend 64 ∧ t.regs 2 = sp + 176#64 ∧
      t.regs 1 = (flags.truncate 32).zeroExtend 64 ∧ t.regs 8 = checker ∧ t.regs 9 = err) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3352 = NestedPiece.nested.base + 399 by decide]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨c0, c1, c2, c3, c4⟩ := cells
  x86_steps 1 linked ex room [top, frame, r15]
  x86_steps 1 linked ex room [top, frame, r15, c0, c1, c2, c3, c4]
  x86_steps 1 linked ex room [top, frame, r15, c0, c1, c2, c3, c4]
  have link : sp + 18446744073709551600#64 - 8 = sp + 18446744073709551592#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]
    rfl
  refine ⟨by dsimp only; decide, _, .refl, _, ?_, pushedByte, ⟨by dsimp only; decide, rfl,
    by rw [link]; rfl, by rw [link]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  exact StackBlock.spots_cover
    (os := [(18446744073709551608#64, 8), (18446744073709551600#64, 8)]) (by spot_changes)
    (by decide)

/-- The low byte of the verdict of the program. -/
theorem nestedReturn {bits : BitVec 8} (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp + 18446744073709551600#64) (frame : r 5 = sp + 752#64)
    (value : (r 0).truncate 8 = bits) (kind : bits = 0 ∨ bits = 1) :
    CheckedArrives p ⟨verifyEntry + 3397, r, f, m, fs⟩ (fun t =>
      t.pc = (if bits = 0 then verifyEntry + 2855 else verifyEntry + 3413) ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ (∀ j ∈ [3, 5, 12, 13, 14, 15], t.regs j = r j) ∧
      t.mem = storeLE 1 m (sp + 8#64) (r 0)) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3397 = NestedPiece.nested.base + 444 by decide]
  x86_steps 1 linked ex room [top, frame, value]
  rcases kind with rfl | rfl
  · x86_steps 1 linked ex room [top, frame, value, zeroResult, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
      by simp [put_apply], rfl⟩
  · x86_steps 1 linked ex room [top, frame, value, oneResult, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
      by simp [put_apply], rfl⟩

/-- The call that cuts the stack to one element. -/
theorem nestedCut (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 48#64) 8 = out) :
    CheckedArrives p ⟨verifyEntry + 3413, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m Witness.resizeEntry (verifyEntry + 3430) t ∧ t.regs 7 = out ∧
      t.regs 6 = 1) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3413 = NestedPiece.nested.base + 460 by decide]
  x86_steps 1 linked ex room [top, frame, cell]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- Then the size of the redeem script is tested. -/
theorem nestedSize (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (small : l ≤ 520)
    (size : readLE m (sp + 268#64) 4 = heldSize l) :
    CheckedArrives p ⟨verifyEntry + 3430, r, f, m, fs⟩ (fun t =>
      t.pc = (if l ≤ 28 then verifyEntry + 3443 else verifyEntry + 3697) ∧ t.fsBase = fs ∧
      NestedKept r t ∧ t.mem = m) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3430 = NestedPiece.nested.base + 477 by decide]
  x86_steps 1 linked ex room [frame, size, heldSize_low small, Counts.low28, heldTest small]
  by_cases le : l ≤ 28
  · simp only [le, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ => rfl, rfl⟩
  · simp only [le, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ => rfl, rfl⟩

/-- Without the clean-stack flag the success exit follows for a short redeem
script. -/
theorem nestedExit (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 88#64) 4 = flags)
    (clean : flags &&& 256#64 = 0) :
    CheckedArrives p ⟨verifyEntry + 3443, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1021 ∧ t.fsBase = fs ∧ NestedKept r t ∧ t.mem = m) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3443 = NestedPiece.nested.base + 490 by decide]
  have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (flags &&& 256#64)) == 0#64) = true := by
    rw [clean]
    decide
  x86_steps 1 linked ex room [frame, cell, test, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ _ => rfl, rfl⟩

end BtcLean.Impl.ISA.X86.ScriptHash
