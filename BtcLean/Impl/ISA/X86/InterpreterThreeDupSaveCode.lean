import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The three copies of OP_3DUP on x86-64

  OP_3DUP first copies the top three elements to vectors in the frame.

  Checked claims:
  * Too few elements lead to the exit for a missing operand.
  * The machine steps of each part of the three copies.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def enterRaw := isa_region coreAMD64EvalScript 4097 68
private def enterCode := enterRaw.val
private def enterPart : Slice := ⟨4097, enterCode, _, by decide +kernel, enterRaw.property⟩

private def lowRaw := isa_region coreAMD64EvalScript 18228 215
private def lowCode := lowRaw.val
private def lowPart : Slice := ⟨18228, lowCode, _, by decide +kernel, lowRaw.property⟩

private def saveRaw := isa_region coreAMD64EvalScript 18371 368
private def saveCode := saveRaw.val
private def savePart : Slice := ⟨18371, saveCode, _, by decide +kernel, saveRaw.property⟩

private def nullRaw := isa_region coreAMD64EvalScript 19436 14
private def nullCode := nullRaw.val
private def nullPart : Slice := ⟨19436, nullCode, _, by decide +kernel, nullRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 19633 32
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨19633, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- OP_3DUP finds fewer than three elements. -/
theorem threeDupFew : FewCode 4097 10992 2 := by
  few_code 2 enterPart enterCode 0

/-- The code finds the third element and asks for a block. -/
theorem threeDupFirst : SaveStart 448#64 3 3 4097 18288 18285 (fun _ _ => True)
    (fun head n g => g 3 = head ∧ g 13 = word n) := by
  save_first 3 2 enterPart enterCode lowPart lowCode 0 lowPart lowCode 194 448#64
    (fun r head n => put (put r 3 head) 13 (word n))

/-- The registers of the copy of the third element. -/
def threeDupFirstRegs (g : Nat → Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put g 13 (b + word n)) 3 (word n)

/-- The copy of the third element starts. -/
theorem threeDupFirstHold : SaveHold 448#64 3 18288 18341 18344
    (fun head n g => g 3 = head ∧ g 13 = word n) threeDupFirstRegs := by
  save_hold 3 lowPart lowCode 60 lowPart lowCode 201 448#64 threeDupFirstRegs

/-- The new block for the third element. -/
theorem threeDupFirstGot (p : Permissions) : GotCode p 18285 18288 := by
  got_code lowPart lowCode 57 60

/-- The copy of the third element returns. -/
theorem threeDupFirstBack (p : Permissions) (g : Nat → Word) (n : Nat) :
    BackCode p (threeDupFirstRegs g n) 18341 18344 id := by
  back_code lowPart lowCode 113 116

/-- The copy of the third element is complete. -/
theorem threeDupFirstFinish : SaveFinish 448#64 18344 18371 threeDupFirstRegs
    (fun vec r => r 0 = vec ∧ r 6 = 12297829382473034411#64) := by
  save_finish lowPart lowCode 116 threeDupFirstRegs

/-- The code finds the second element and asks for a block. -/
theorem threeDupSecond : SaveStart 480#64 2 2 18371 18503 18500
    (fun vec r => r 0 = vec ∧ r 6 = 12297829382473034411#64)
    (fun head n g => g 3 = head ∧ g 13 = word n) := by
  save_next 2 savePart saveCode 0 nullPart nullCode 0 480#64
    (fun r head n => put (put r 3 head) 13 (word n))

/-- The registers of the copy of the second element. -/
def threeDupSecondRegs (g : Nat → Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put g 13 (b + word n)) 3 (word n)

/-- The copy of the second element starts. -/
theorem threeDupSecondHold : SaveHold 480#64 2 18503 18560 18563
    (fun head n g => g 3 = head ∧ g 13 = word n) threeDupSecondRegs := by
  save_hold 2 savePart saveCode 132 bytePart byteCode 16 480#64 threeDupSecondRegs

/-- The new block for the second element. -/
theorem threeDupSecondGot (p : Permissions) : GotCode p 18500 18503 := by
  got_code savePart saveCode 129 132

/-- The copy of the second element returns. -/
theorem threeDupSecondBack (p : Permissions) (g : Nat → Word) (n : Nat) :
    BackCode p (threeDupSecondRegs g n) 18560 18563 id := by
  back_code savePart saveCode 189 192

/-- The copy of the second element is complete. -/
theorem threeDupSecondFinish : SaveFinish 480#64 18563 18580 threeDupSecondRegs
    (fun vec r => r 0 = vec) := by
  save_finish savePart saveCode 192 threeDupSecondRegs

/-- The code finds the top element and asks for a block. -/
theorem threeDupThird : SaveStart 512#64 1 1 18580 18661 18658 (fun vec r => r 0 = vec)
    (fun head n g => g 13 = head ∧ g 3 = word n) := by
  save_start 1 savePart saveCode 209 nullPart nullCode 7 512#64
    (fun r head n => put (put r 13 head) 3 (word n))

/-- The registers of the copy of the top element. -/
def threeDupThirdRegs (g : Nat → Word) (n : Nat) (_ : Word) : Nat → Word := put g 3 (word n)

/-- The copy of the top element starts. -/
theorem threeDupThirdHold : SaveHold 512#64 1 18661 18719 18722
    (fun head n g => g 13 = head ∧ g 3 = word n) threeDupThirdRegs := by
  save_hold 1 savePart saveCode 290 bytePart byteCode 0 512#64 threeDupThirdRegs

/-- The new block for the top element. -/
theorem threeDupThirdGot (p : Permissions) : GotCode p 18658 18661 := by
  got_code savePart saveCode 287 290

/-- The copy of the top element returns. -/
theorem threeDupThirdBack (p : Permissions) (g : Nat → Word) (n : Nat) :
    BackCode p (threeDupThirdRegs g n) 18719 18722 id := by
  back_code savePart saveCode 348 351

/-- The copy of the top element is complete. -/
theorem threeDupThirdFinish : SaveFinish 512#64 18722 18739 threeDupThirdRegs
    (fun vec r => r 0 = vec) := by
  save_finish savePart saveCode 351 threeDupThirdRegs

end BtcLean.Impl.ISA.X86.Interpreter
