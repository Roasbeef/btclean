import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The two copies of OP_2OVER on x86-64

  OP_2OVER first copies two elements to vectors in the frame.

  Checked claims:
  * Too few elements lead to the exit for a missing operand.
  * The machine steps of each part of the two copies.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def enterRaw := isa_region coreAMD64EvalScript 4179 68
private def enterCode := enterRaw.val
private def enterPart : Slice := ⟨4179, enterCode, _, by decide +kernel, enterRaw.property⟩

private def saveRaw := isa_region coreAMD64EvalScript 14866 352
private def saveCode := saveRaw.val
private def savePart : Slice := ⟨14866, saveCode, _, by decide +kernel, saveRaw.property⟩

private def nullRaw := isa_region coreAMD64EvalScript 15641 7
private def nullCode := nullRaw.val
private def nullPart : Slice := ⟨15641, nullCode, _, by decide +kernel, nullRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 15759 16
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨15759, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- OP_2OVER finds fewer than four elements. -/
theorem twoOverFew : FewCode 4179 11041 3 := by
  few_code 3 enterPart enterCode 0

/-- The code finds the fourth element and asks for a block. -/
theorem twoOverFirst : SaveStart 544#64 4 4 4179 14926 14923 (fun _ _ _ => True)
    (fun head n g => g 3 = head ∧ g 13 = word n) := by
  save_first 4 3 enterPart enterCode savePart saveCode 0 savePart saveCode 194 544#64
    (fun r head n => put (put r 3 head) 13 (word n))

/-- The registers of the copy of the fourth element. -/
def twoOverFirstRegs (g : Nat → Word) (_ : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put g 13 (b + word n)) 3 (word n)

/-- The copy of the fourth element starts. -/
theorem twoOverFirstHold : SaveHold 544#64 4 14926 14979 (fun _ => 14982)
    (fun head n g => g 3 = head ∧ g 13 = word n) twoOverFirstRegs (fun _ b t => t.regs 1 = b) := by
  save_hold 4 savePart saveCode 60 savePart saveCode 201 544#64 twoOverFirstRegs

/-- The new block for the fourth element. -/
theorem twoOverFirstGot (p : Permissions) : GotCode p 14923 14926 := by
  got_code savePart saveCode 57 60

/-- The copy of the fourth element returns. -/
theorem twoOverFirstBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap
      (twoOverFirstRegs g (out + word (24 * count)) n) 14979 14982
      (fun b t => t.regs 1 = b) := by
  back_code savePart saveCode 113 116

/-- The copy of the fourth element is complete. -/
theorem twoOverFirstFinish : SaveFinish 544#64 (fun _ => 14982) (fun _ => 15009) twoOverFirstRegs
    (fun _ b t => t.regs 1 = b) (fun vec _ _ _ r => r 0 = vec ∧ r 6 = 12297829382473034411#64)
      (fun _ => True) := by
  save_finish savePart saveCode 116 twoOverFirstRegs

/-- The code finds the third element and asks for a block. -/
theorem twoOverSecond : SaveStart 576#64 3 3 15009 15141 15138
    (fun vec _ r => r 0 = vec ∧ r 6 = 12297829382473034411#64)
    (fun head n g => g 3 = head ∧ g 13 = word n) := by
  save_next 3 savePart saveCode 143 nullPart nullCode 0 576#64
    (fun r head n => put (put r 3 head) 13 (word n))

/-- The registers of the copy of the third element. -/
def twoOverSecondRegs (g : Nat → Word) (_ : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put g 13 (b + word n)) 3 (word n)

/-- The copy of the third element starts. -/
theorem twoOverSecondHold : SaveHold 576#64 3 15141 15198 (fun _ => 15201)
    (fun head n g => g 3 = head ∧ g 13 = word n) twoOverSecondRegs (fun _ b t => t.regs 1 = b) := by
  save_hold 3 savePart saveCode 275 bytePart byteCode 0 576#64 twoOverSecondRegs

/-- The new block for the third element. -/
theorem twoOverSecondGot (p : Permissions) : GotCode p 15138 15141 := by
  got_code savePart saveCode 272 275

/-- The copy of the third element returns. -/
theorem twoOverSecondBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat)
    (g : Nat → Word)
    (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap
      (twoOverSecondRegs g (out + word (24 * count)) n) 15198 15201
      (fun b t => t.regs 1 = b) := by
  back_code savePart saveCode 332 335

/-- The copy of the third element is complete. -/
theorem twoOverSecondFinish : SaveFinish 576#64 (fun _ => 15201) (fun _ => 15218) twoOverSecondRegs
    (fun _ b t => t.regs 1 = b) (fun vec _ _ _ r => r 0 = vec) (fun _ => True) := by
  save_finish savePart saveCode 335 twoOverSecondRegs

end BtcLean.Impl.ISA.X86.Interpreter
