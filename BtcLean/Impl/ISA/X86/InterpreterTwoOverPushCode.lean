import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The two pushes of OP_2OVER on x86-64

  OP_2OVER then pushes both vectors. A full stack grows through a call.

  Checked claims:
  * The machine steps of each part of the two pushes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def pushRaw := isa_region coreAMD64EvalScript 15218 369
private def pushCode := pushRaw.val
private def pushPart : Slice := ⟨15218, pushCode, _, by decide +kernel, pushRaw.property⟩

private def growRaw := isa_region coreAMD64EvalScript 15648 111
private def growCode := growRaw.val
private def growPart : Slice := ⟨15648, growCode, _, by decide +kernel, growRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 15775 64
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨15775, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- The code compares the end of the stack with the end of its block for
the first vector. -/
theorem twoOverThird : PushStart 544#64 (fun _ => 15218) 15302 15299 15697
    (fun vec _ _ _ r => r 0 = vec)
    (fun vec g => g 14 = vec) (fun place n _ g => g 14 = place ∧ g 15 = word n) := by
  push_start 3 pushPart pushCode 0 growPart growCode 14 growPart growCode 7
    (fun r sp vec => put (put (put r 14 vec) 3 (sp + 544#64)) 13 (sp + 576#64))
    (fun r _ place n => put (put r 14 place) 15 (word n))
    (fun r sp place n => put (put (put (put r 14 place) 15 (word n)) 3 (sp + 544#64)) 13
      (sp + 576#64))

/-- The registers of the push of the first vector. -/
def twoOverThirdRegs (g : Nat → Word) (_ : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put g 15 (b + word n)) 3 (word n)

/-- The copy of the first vector starts. -/
theorem twoOverThirdHold : PushHold 544#64 15302 15360 (fun _ => 15363)
    (fun place n _ g => g 14 = place ∧ g 15 = word n) twoOverThirdRegs
      (fun _ b t => t.regs 1 = b) := by
  push_hold pushPart pushCode 84 bytePart byteCode 0 twoOverThirdRegs

/-- The new block for the first vector. -/
theorem twoOverThirdGot (p : Permissions) : GotCode p 15299 15302 := by
  got_code pushPart pushCode 81 84

/-- The copy of the first vector returns. -/
theorem twoOverThirdBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (t : Word) (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap (twoOverThirdRegs g t n)
      15360 15363 (fun b t => t.regs 1 = b) := by
  back_code pushPart pushCode 142 145

/-- The first vector is on the stack. -/
theorem twoOverThirdFinish : PushFinish (fun _ => 15363)
    (fun _ => 15396) (fun place n _ g => g 14 = place ∧ g 15 = word n)
    twoOverThirdRegs (fun _ b t => t.regs 1 = b) (fun place _ _ r => r 14 = place) := by
  intro n
  push_finish 3 pushPart pushCode 145 twoOverThirdRegs

/-- The first vector is on a larger stack. -/
theorem twoOverThirdGrown : PushGrown 544#64 15697 (fun _ => 15396)
    (fun vec g => g 14 = vec) (fun place _ _ r => r 14 = place) := by
  push_grown 14 growPart growCode 49

/-- The code compares the end of the stack with the end of its block for
the second vector. -/
theorem twoOverFourth : PushStart 576#64 (fun _ => 15396) 15483 15480 15738
    (fun _ place _ _ r => r 14 = place)
    (fun _ _ => True) (fun place n _ g => g 14 = place ∧ g 15 = word n) := by
  push_start 3 pushPart pushCode 178 growPart growCode 58 growPart growCode 0
    (fun r sp _ => put (put r 13 (sp + 576#64)) 3 (sp + 544#64))
    (fun r _ _ n => put r 15 (word n))
    (fun r sp _ n => put (put (put r 15 (word n)) 13 (sp + 576#64)) 3 (sp + 544#64))

/-- The registers of the push of the second vector. -/
def twoOverFourthRegs (g : Nat → Word) (t : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put (put g 15 (b + word n)) 3 t) 13 (word n)

/-- The copy of the second vector starts. -/
theorem twoOverFourthHold : PushHold 576#64 15483 15544 (fun n => if n = 0 then 15798 else 15550)
    (fun place n _ g => g 14 = place ∧ g 15 = word n) twoOverFourthRegs
      (fun n b t => t.regs 1 = b + word n) := by
  push_hold pushPart pushCode 265 bytePart byteCode 21 twoOverFourthRegs

/-- The new block for the second vector. -/
theorem twoOverFourthGot (p : Permissions) : GotCode p 15480 15483 := by
  got_code pushPart pushCode 262 265

/-- The copy of the second vector returns. -/
theorem twoOverFourthBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat)
    (g : Nat → Word)
    (t : Word) (n : Nat) (some : 1 < n) : BackCode p fs sp vec out count cap
      (twoOverFourthRegs g t n)
      15544 (if n = 0 then 15798 else 15550)
      (fun b t => t.regs 1 = b + word n) := by
  rw [ite_eq_right (show ¬n = 0 by omega)]
  back_add pushPart pushCode 326 332 twoOverFourthRegs

/-- The second vector is on the stack. -/
theorem twoOverFourthFinish : PushFinish (fun n => if n = 0 then 15798 else 15550)
    (fun n => if n = 0 then 15605 else 15587) (fun place n _ g => g 14 = place ∧ g 15 = word n)
    twoOverFourthRegs (fun n b t => t.regs 1 = b + word n) (fun _ t n r => n ≠ 0 → r 3 = t) := by
  intro n
  rcases eq_or_ne n 0 with rfl | zero
  · push_empty bytePart byteCode 23 42 twoOverFourthRegs growPart growCode 97
  · simp only [zero, ↓reduceIte]
    push_finish 3 pushPart pushCode 332 twoOverFourthRegs

/-- The second vector is on a larger stack. -/
theorem twoOverFourthGrown : PushGrown 576#64 15738 (fun n => if n = 0 then 15605 else 15587)
    (fun _ _ => True) (fun _ t n r => n ≠ 0 → r 3 = t) := by
  push_grown_last growPart growCode 90

end BtcLean.Impl.ISA.X86.Interpreter
