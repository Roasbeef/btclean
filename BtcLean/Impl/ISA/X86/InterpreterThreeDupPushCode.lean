import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The first two pushes of OP_3DUP on x86-64

  OP_3DUP then pushes the vectors. A full stack grows through a call.

  Checked claims:
  * The machine steps of each part of the first two pushes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def pushRaw := isa_region coreAMD64EvalScript 18739 403
private def pushCode := pushRaw.val
private def pushPart : Slice := ⟨18739, pushCode, _, by decide +kernel, pushRaw.property⟩

private def growRaw := isa_region coreAMD64EvalScript 19450 116
private def growCode := growRaw.val
private def growPart : Slice := ⟨19450, growCode, _, by decide +kernel, growRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 19675 32
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨19675, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- The code compares the end of the stack with the end of its block for
the first vector. -/
theorem threeDupFourth : PushStart 448#64 (fun _ => 18739) 18838 18835 19557
    (fun vec _ _ _ r => r 0 = vec)
    (fun vec g => g 15 = vec) (fun place n w g => g 15 = place ∧ w = word n) := by
  push_start 4 pushPart pushCode 0 growPart growCode 65 growPart growCode 0
    (fun r sp vec => put (put (put (put r 15 vec) 3 (sp + 448#64)) 13 (sp + 480#64)) 14
      (sp + 512#64))
    (fun r _ place _ => put r 15 place)
    (fun r sp place _ => put (put (put (put r 15 place) 3 (sp + 448#64)) 13 (sp + 480#64)) 14
      (sp + 512#64))

/-- The registers of the push of the first vector. -/
def threeDupFourthRegs (g : Nat → Word) (_ : Word) (n : Nat) (_ : Word) : Nat → Word :=
  put g 3 (word n)

/-- The copy of the first vector starts. -/
theorem threeDupFourthHold : PushHold 448#64 18838 18903 (fun _ => 18906)
    (fun place n w g => g 15 = place ∧ w = word n) threeDupFourthRegs
      (fun _ b t => t.regs 1 = b) := by
  push_hold pushPart pushCode 99 bytePart byteCode 0 threeDupFourthRegs

/-- The new block for the first vector. -/
theorem threeDupFourthGot (p : Permissions) : GotCode p 18835 18838 := by
  got_code pushPart pushCode 96 99

/-- The copy of the first vector returns. -/
theorem threeDupFourthBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat)
    (g : Nat → Word)
    (t : Word) (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap (threeDupFourthRegs g t n)
      18903 18906 (fun b t => t.regs 1 = b) := by
  back_code pushPart pushCode 164 167

/-- The first vector is on the stack. -/
theorem threeDupFourthFinish : PushFinish (fun _ => 18906)
    (fun _ => 18939) (fun place n w g => g 15 = place ∧ w = word n)
    threeDupFourthRegs (fun _ b t => t.regs 1 = b) (fun place _ _ r => r 15 = place) := by
  intro n
  push_finish 3 pushPart pushCode 167 threeDupFourthRegs

/-- The first vector is on a larger stack. -/
theorem threeDupFourthGrown : PushGrown 448#64 19557 (fun _ => 18939)
    (fun vec g => g 15 = vec) (fun place _ _ r => r 15 = place) := by
  push_grown 15 growPart growCode 107

/-- The code compares the end of the stack with the end of its block for
the second vector. -/
theorem threeDupFifth : PushStart 480#64 (fun _ => 18939) 19041 19038 19506
    (fun _ place _ _ r => r 15 = place)
    (fun vec g => g 15 = vec) (fun place n w g => g 15 = place ∧ w = word n) := by
  push_start 4 pushPart pushCode 200 growPart growCode 14 growPart growCode 7
    (fun r sp vec => put (put (put (put r 15 vec) 3 (sp + 448#64)) 13 (sp + 480#64)) 14
      (sp + 512#64))
    (fun r _ _ _ => r)
    (fun r sp _ _ => put (put (put r 3 (sp + 448#64)) 13 (sp + 480#64)) 14 (sp + 512#64))

/-- The registers of the push of the second vector. -/
def threeDupFifthRegs (g : Nat → Word) (_ : Word) (n : Nat) (_ : Word) : Nat → Word :=
  put g 3 (word n)

/-- The copy of the second vector starts. -/
theorem threeDupFifthHold : PushHold 480#64 19041 19106 (fun _ => 19109)
    (fun place n w g => g 15 = place ∧ w = word n) threeDupFifthRegs
      (fun _ b t => t.regs 1 = b) := by
  push_hold pushPart pushCode 302 bytePart byteCode 16 threeDupFifthRegs

/-- The new block for the second vector. -/
theorem threeDupFifthGot (p : Permissions) : GotCode p 19038 19041 := by
  got_code pushPart pushCode 299 302

/-- The copy of the second vector returns. -/
theorem threeDupFifthBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat)
    (g : Nat → Word)
    (t : Word) (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap (threeDupFifthRegs g t n)
      19106 19109 (fun b t => t.regs 1 = b) := by
  back_code pushPart pushCode 367 370

/-- The second vector is on the stack. -/
theorem threeDupFifthFinish : PushFinish (fun _ => 19109)
    (fun _ => 19142) (fun place n w g => g 15 = place ∧ w = word n)
    threeDupFifthRegs (fun _ b t => t.regs 1 = b) (fun place _ _ r => r 15 = place) := by
  intro n
  push_finish 3 pushPart pushCode 370 threeDupFifthRegs

/-- The second vector is on a larger stack. -/
theorem threeDupFifthGrown : PushGrown 480#64 19506 (fun _ => 19142)
    (fun vec g => g 15 = vec) (fun place _ _ r => r 15 = place) := by
  push_grown 15 growPart growCode 56

end BtcLean.Impl.ISA.X86.Interpreter
