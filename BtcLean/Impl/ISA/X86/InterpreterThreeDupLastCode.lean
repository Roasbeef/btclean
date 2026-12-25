import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The last push and the releases of OP_3DUP on x86-64

  OP_3DUP pushes the third vector and releases the vectors in the frame.

  Checked claims:
  * The machine steps of each part of the last push.
  * The machine steps before and after each release.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def pushRaw := isa_region coreAMD64EvalScript 19142 213
private def pushCode := pushRaw.val
private def pushPart : Slice := ⟨19142, pushCode, _, by decide +kernel, pushRaw.property⟩

private def freeRaw := isa_region coreAMD64EvalScript 19355 81
private def freeCode := freeRaw.val
private def freePart : Slice := ⟨19355, freeCode, _, by decide +kernel, freeRaw.property⟩

private def growRaw := isa_region coreAMD64EvalScript 19566 67
private def growCode := growRaw.val
private def growPart : Slice := ⟨19566, growCode, _, by decide +kernel, growRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 19707 43
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨19707, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- The code compares the end of the stack with the end of its block for
the third vector. -/
theorem threeDupSixth : PushStart 512#64 (fun _ => 19142) 19244 19241 19612
    (fun _ place _ _ r => r 15 = place)
    (fun _ _ => True) (fun place n w g => g 15 = place ∧ w = word n) := by
  push_start 4 pushPart pushCode 0 growPart growCode 7 growPart growCode 0
    (fun r sp _ => put (put (put r 14 (sp + 512#64)) 3 (sp + 448#64)) 13 (sp + 480#64))
    (fun r _ _ _ => r)
    (fun r sp _ _ => put (put (put r 14 (sp + 512#64)) 3 (sp + 448#64)) 13 (sp + 480#64))

/-- The registers of the push of the third vector. -/
def threeDupSixthRegs (g : Nat → Word) (t : Word) (n : Nat) (_ : Word) : Nat → Word :=
  put (put g 3 t) 13 (word n)

/-- The copy of the third vector starts. -/
theorem threeDupSixthHold : PushHold 512#64 19244 19312 (fun n => if n = 0 then 19709 else 19318)
    (fun place n w g => g 15 = place ∧ w = word n) threeDupSixthRegs
      (fun n b t => t.regs 1 = b + word n) := by
  push_hold pushPart pushCode 102 bytePart byteCode 0 threeDupSixthRegs

/-- The new block for the third vector. -/
theorem threeDupSixthGot (p : Permissions) : GotCode p 19241 19244 := by
  got_code pushPart pushCode 99 102

/-- The copy of the third vector returns. -/
theorem threeDupSixthBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat)
    (g : Nat → Word)
    (t : Word) (n : Nat) (some : 1 < n) : BackCode p fs sp vec out count cap
      (threeDupSixthRegs g t n)
      19312 (if n = 0 then 19709 else 19318)
      (fun b t => t.regs 1 = b + word n) := by
  rw [ite_eq_right (show ¬n = 0 by omega)]
  back_add pushPart pushCode 170 176 threeDupSixthRegs

/-- The third vector is on the stack. -/
theorem threeDupSixthFinish : PushFinish (fun n => if n = 0 then 19709 else 19318)
    (fun n => if n = 0 then 19373 else 19355) (fun place n w g => g 15 = place ∧ w = word n)
    threeDupSixthRegs (fun n b t => t.regs 1 = b + word n) (fun _ t n r => n ≠ 0 → r 3 = t) := by
  intro n
  rcases eq_or_ne n 0 with rfl | zero
  · push_empty bytePart byteCode 2 21 threeDupSixthRegs growPart growCode 53
  · simp only [zero, ↓reduceIte]
    push_finish 3 pushPart pushCode 176 threeDupSixthRegs

/-- The third vector is on a larger stack. -/
theorem threeDupSixthGrown : PushGrown 512#64 19612 (fun n => if n = 0 then 19373 else 19355)
    (fun _ _ => True) (fun _ t n r => n ≠ 0 → r 3 = t) := by
  push_grown_last growPart growCode 46

/-- The code releases the third vector unless it is empty. -/
theorem threeDupThirdFree : FreeStart 512#64 (fun n => if n = 0 then 19373 else 19355) 19373 19373
    (fun t n r => n ≠ 0 → r 3 = t) := by
  free_first freePart freeCode 0

/-- The code after that. -/
theorem threeDupThirdFreed : FreeBack 19373 19373 := fun _ _ _ _ _ _ _ top =>
  ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, fun _ _ => rfl, rfl⟩

/-- The code releases the second vector unless it is empty. -/
theorem threeDupSecondFree : FreeStart 480#64 (fun _ => 19373) 19400 19400 (fun _ _ _ => True) := by
  free_start freePart freeCode 18

/-- The code after that. -/
theorem threeDupSecondFreed : FreeBack 19400 19400 := fun _ _ _ _ _ _ _ top =>
  ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, fun _ _ => rfl, rfl⟩

/-- The code releases the first vector unless it is empty. -/
theorem threeDupFirstFree : FreeStart 448#64 (fun _ => 19400) 19431 638 (fun _ _ _ => True) := by
  free_start freePart freeCode 45

/-- The code after that. -/
theorem threeDupFirstFreed : FreeBack 19431 638 := by
  free_back freePart freeCode 76

end BtcLean.Impl.ISA.X86.Interpreter
