import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The two pushes of OP_2DUP on x86-64

  OP_2DUP then pushes both vectors. A full stack grows through a call.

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

private def pushRaw := isa_region coreAMD64EvalScript 22459 369
private def pushCode := pushRaw.val
private def pushPart : Slice := ⟨22459, pushCode, _, by decide +kernel, pushRaw.property⟩

private def growRaw := isa_region coreAMD64EvalScript 22896 111
private def growCode := growRaw.val
private def growPart : Slice := ⟨22896, growCode, _, by decide +kernel, growRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 23039 74
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨23039, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- The code compares the end of the stack with the end of its block for
the first vector. -/
theorem twoDupThird : PushStart 384#64 (fun _ => 22459) 22543 22540 22931
    (fun vec _ _ _ r => r 0 = vec)
    (fun vec g => g 14 = vec) (fun place n _ g => g 14 = place ∧ g 15 = word n) := by
  push_start 3 pushPart pushCode 0 growPart growCode 0 growPart growCode 51
    (fun r sp vec => put (put (put r 14 vec) 3 (sp + 384#64)) 13 (sp + 416#64))
    (fun r _ place n => put (put r 14 place) 15 (word n))
    (fun r sp place n => put (put (put (put r 14 place) 15 (word n)) 3 (sp + 384#64)) 13
      (sp + 416#64))

/-- The registers of the push of the first vector. -/
def twoDupThirdRegs (g : Nat → Word) (_ : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put g 15 (b + word n)) 3 (word n)

/-- The copy of the first vector starts. -/
theorem twoDupThirdHold : PushHold 384#64 22543 22601 (fun _ => 22604)
    (fun place n _ g => g 14 = place ∧ g 15 = word n) twoDupThirdRegs
      (fun _ b t => t.regs 1 = b) := by
  push_hold pushPart pushCode 84 bytePart byteCode 28 twoDupThirdRegs

/-- The new block for the first vector. -/
theorem twoDupThirdGot (p : Permissions) : GotCode p 22540 22543 := by
  got_code pushPart pushCode 81 84

/-- The copy of the first vector returns. -/
theorem twoDupThirdBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (t : Word) (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap (twoDupThirdRegs g t n)
      22601 22604 (fun b t => t.regs 1 = b) := by
  back_code pushPart pushCode 142 145

/-- The first vector is on the stack. -/
theorem twoDupThirdFinish : PushFinish (fun _ => 22604)
    (fun _ => 22637) (fun place n _ g => g 14 = place ∧ g 15 = word n)
    twoDupThirdRegs (fun _ b t => t.regs 1 = b) (fun place _ _ r => r 14 = place) := by
  intro n
  push_finish 3 pushPart pushCode 145 twoDupThirdRegs

/-- The first vector is on a larger stack. -/
theorem twoDupThirdGrown : PushGrown 384#64 22931 (fun _ => 22637)
    (fun vec g => g 14 = vec) (fun place _ _ r => r 14 = place) := by
  push_grown 14 growPart growCode 35

/-- The code compares the end of the stack with the end of its block for
the second vector. -/
theorem twoDupFourth : PushStart 416#64 (fun _ => 22637) 22724 22721 22986
    (fun _ place _ _ r => r 14 = place)
    (fun _ _ => True) (fun place n _ g => g 14 = place ∧ g 15 = word n) := by
  push_start 3 pushPart pushCode 178 growPart growCode 58 growPart growCode 44
    (fun r sp _ => put (put r 13 (sp + 416#64)) 3 (sp + 384#64))
    (fun r _ _ n => put r 15 (word n))
    (fun r sp _ n => put (put (put r 15 (word n)) 13 (sp + 416#64)) 3 (sp + 384#64))

/-- The registers of the push of the second vector. -/
def twoDupFourthRegs (g : Nat → Word) (t : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put (put g 15 (b + word n)) 3 t) 13 (word n)

/-- The copy of the second vector starts. -/
theorem twoDupFourthHold : PushHold 416#64 22724 22785 (fun n => if n = 0 then 23041 else 22791)
    (fun place n _ g => g 14 = place ∧ g 15 = word n) twoDupFourthRegs
      (fun n b t => t.regs 1 = b + word n) := by
  push_hold pushPart pushCode 265 bytePart byteCode 0 twoDupFourthRegs

/-- The new block for the second vector. -/
theorem twoDupFourthGot (p : Permissions) : GotCode p 22721 22724 := by
  got_code pushPart pushCode 262 265

/-- The copy of the second vector returns. -/
theorem twoDupFourthBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (t : Word) (n : Nat) (some : 1 < n) : BackCode p fs sp vec out count cap
      (twoDupFourthRegs g t n)
      22785 (if n = 0 then 23041 else 22791)
      (fun b t => t.regs 1 = b + word n) := by
  rw [ite_eq_right (show ¬n = 0 by omega)]
  back_add pushPart pushCode 326 332 twoDupFourthRegs

/-- The second vector is on the stack. -/
theorem twoDupFourthFinish : PushFinish (fun n => if n = 0 then 23041 else 22791)
    (fun n => if n = 0 then 22846 else 22828) (fun place n _ g => g 14 = place ∧ g 15 = word n)
    twoDupFourthRegs (fun n b t => t.regs 1 = b + word n) (fun _ t n r => n ≠ 0 → r 3 = t) := by
  intro n
  rcases eq_or_ne n 0 with rfl | zero
  · push_empty bytePart byteCode 2 21 twoDupFourthRegs growPart growCode 97
  · simp only [zero, ↓reduceIte]
    push_finish 3 pushPart pushCode 332 twoDupFourthRegs

/-- The second vector is on a larger stack. -/
theorem twoDupFourthGrown : PushGrown 416#64 22986 (fun n => if n = 0 then 22846 else 22828)
    (fun _ _ => True) (fun _ t n r => n ≠ 0 → r 3 = t) := by
  push_grown_last growPart growCode 90

end BtcLean.Impl.ISA.X86.Interpreter
