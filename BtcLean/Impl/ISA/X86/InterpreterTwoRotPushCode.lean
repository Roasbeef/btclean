import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The two pushes of OP_2ROT on x86-64

  OP_2ROT pushes both vectors after the other elements have moved down.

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

private def pushRaw := isa_region coreAMD64EvalScript 21416 372
private def pushCode := pushRaw.val
private def pushPart : Slice := ⟨21416, pushCode, _, by decide +kernel, pushRaw.property⟩

private def growRaw := isa_region coreAMD64EvalScript 21849 111
private def growCode := growRaw.val
private def growPart : Slice := ⟨21849, growCode, _, by decide +kernel, growRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 21981 64
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨21981, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- The code compares the end of the stack with the end of its block for
the first vector. -/
theorem twoRotThird : PushStart 608#64 (fun _ => 21416) 21503 21500 21898
    (fun _ place _ _ r => r 14 = place)
    (fun vec g => g 14 = vec) (fun place n _ g => g 14 = place ∧ g 15 = word n) := by
  push_start 3 pushPart pushCode 0 growPart growCode 14 growPart growCode 7
    (fun r sp vec => put (put (put r 14 vec) 3 (sp + 608#64)) 13 (sp + 640#64))
    (fun r _ _ n => put r 15 (word n))
    (fun r sp _ n => put (put (put r 15 (word n)) 3 (sp + 608#64)) 13 (sp + 640#64))

/-- The registers of the push of the first vector. -/
def twoRotThirdRegs (g : Nat → Word) (_ : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put g 15 (b + word n)) 3 (word n)

/-- The copy of the first vector starts. -/
theorem twoRotThirdHold : PushHold 608#64 21503 21561 (fun _ => 21564)
    (fun place n _ g => g 14 = place ∧ g 15 = word n) twoRotThirdRegs
      (fun _ b t => t.regs 1 = b) := by
  push_hold pushPart pushCode 87 bytePart byteCode 23 twoRotThirdRegs

/-- The new block for the first vector. -/
theorem twoRotThirdGot (p : Permissions) : GotCode p 21500 21503 := by
  got_code pushPart pushCode 84 87

/-- The copy of the first vector returns. -/
theorem twoRotThirdBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (t : Word) (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap (twoRotThirdRegs g t n)
      21561 21564 (fun b t => t.regs 1 = b) := by
  back_code pushPart pushCode 145 148

/-- The first vector is on the stack. -/
theorem twoRotThirdFinish : PushFinish (fun _ => 21564)
    (fun _ => 21597) (fun place n _ g => g 14 = place ∧ g 15 = word n)
    twoRotThirdRegs (fun _ b t => t.regs 1 = b) (fun place _ _ r => r 14 = place) := by
  intro n
  push_finish 3 pushPart pushCode 148 twoRotThirdRegs

/-- The first vector is on a larger stack. -/
theorem twoRotThirdGrown : PushGrown 608#64 21898 (fun _ => 21597)
    (fun vec g => g 14 = vec) (fun place _ _ r => r 14 = place) := by
  push_grown 14 growPart growCode 49

/-- The code compares the end of the stack with the end of its block for
the second vector. -/
theorem twoRotFourth : PushStart 640#64 (fun _ => 21597) 21684 21681 21939
    (fun _ place _ _ r => r 14 = place)
    (fun _ _ => True) (fun place n _ g => g 14 = place ∧ g 15 = word n) := by
  push_start 3 pushPart pushCode 181 growPart growCode 58 growPart growCode 0
    (fun r sp _ => put (put r 13 (sp + 640#64)) 3 (sp + 608#64))
    (fun r _ _ n => put r 15 (word n))
    (fun r sp _ n => put (put (put r 15 (word n)) 13 (sp + 640#64)) 3 (sp + 608#64))

/-- The registers of the push of the second vector. -/
def twoRotFourthRegs (g : Nat → Word) (t : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put (put g 15 (b + word n)) 3 t) 13 (word n)

/-- The copy of the second vector starts. -/
theorem twoRotFourthHold : PushHold 640#64 21684 21745 (fun n => if n = 0 then 21983 else 21751)
    (fun place n _ g => g 14 = place ∧ g 15 = word n) twoRotFourthRegs
      (fun n b t => t.regs 1 = b + word n) := by
  push_hold pushPart pushCode 268 bytePart byteCode 0 twoRotFourthRegs

/-- The new block for the second vector. -/
theorem twoRotFourthGot (p : Permissions) : GotCode p 21681 21684 := by
  got_code pushPart pushCode 265 268

/-- The copy of the second vector returns. -/
theorem twoRotFourthBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (t : Word) (n : Nat) (some : 1 < n) : BackCode p fs sp vec out count cap
      (twoRotFourthRegs g t n)
      21745 (if n = 0 then 21983 else 21751)
      (fun b t => t.regs 1 = b + word n) := by
  rw [ite_eq_right (show ¬n = 0 by omega)]
  back_add pushPart pushCode 329 335 twoRotFourthRegs

/-- The second vector is on the stack. -/
theorem twoRotFourthFinish : PushFinish (fun n => if n = 0 then 21983 else 21751)
    (fun n => if n = 0 then 21806 else 21788) (fun place n _ g => g 14 = place ∧ g 15 = word n)
    twoRotFourthRegs (fun n b t => t.regs 1 = b + word n) (fun _ t n r => n ≠ 0 → r 3 = t) := by
  intro n
  rcases eq_or_ne n 0 with rfl | zero
  · push_empty bytePart byteCode 2 21 twoRotFourthRegs growPart growCode 97
  · simp only [zero, ↓reduceIte]
    push_finish 3 pushPart pushCode 335 twoRotFourthRegs

/-- The second vector is on a larger stack. -/
theorem twoRotFourthGrown : PushGrown 640#64 21939 (fun n => if n = 0 then 21806 else 21788)
    (fun _ _ => True) (fun _ t n r => n ≠ 0 → r 3 = t) := by
  push_grown_last growPart growCode 90

end BtcLean.Impl.ISA.X86.Interpreter
