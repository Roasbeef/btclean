import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The two copies of OP_2DUP on x86-64

  OP_2DUP first copies two elements to vectors in the frame.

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

private def enterRaw := isa_region coreAMD64EvalScript 4015 68
private def enterCode := enterRaw.val
private def enterPart : Slice := ⟨4015, enterCode, _, by decide +kernel, enterRaw.property⟩

private def saveRaw := isa_region coreAMD64EvalScript 22163 296
private def saveCode := saveRaw.val
private def savePart : Slice := ⟨22163, saveCode, _, by decide +kernel, saveRaw.property⟩

private def nullRaw := isa_region coreAMD64EvalScript 22882 14
private def nullCode := nullRaw.val
private def nullPart : Slice := ⟨22882, nullCode, _, by decide +kernel, nullRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 23007 32
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨23007, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- OP_2DUP finds fewer than two elements. -/
theorem twoDupFew : FewCode 4015 10681 1 := by
  few_code 1 enterPart enterCode 0

/-- The code finds the second element and asks for a block. -/
theorem twoDupFirst : SaveStart 384#64 2 2 4015 22223 22220 (fun _ _ _ => True)
    (fun head n g => g 3 = head ∧ g 13 = word n) := by
  save_first 2 1 enterPart enterCode savePart saveCode 0 nullPart nullCode 0 384#64
    (fun r head n => put (put r 3 head) 13 (word n))

/-- The registers of the copy of the second element. -/
def twoDupFirstRegs (g : Nat → Word) (_ : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put g 13 (b + word n)) 3 (word n)

/-- The copy of the second element starts. -/
theorem twoDupFirstHold : SaveHold 384#64 2 22223 22280 (fun _ => 22283)
    (fun head n g => g 3 = head ∧ g 13 = word n) twoDupFirstRegs (fun _ b t => t.regs 1 = b) := by
  save_hold 2 savePart saveCode 60 bytePart byteCode 16 384#64 twoDupFirstRegs

/-- The new block for the second element. -/
theorem twoDupFirstGot (p : Permissions) : GotCode p 22220 22223 := by
  got_code savePart saveCode 57 60

/-- The copy of the second element returns. -/
theorem twoDupFirstBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap
      (twoDupFirstRegs g (out + word (24 * count)) n) 22280 22283
      (fun b t => t.regs 1 = b) := by
  back_code savePart saveCode 117 120

/-- The copy of the second element is complete. -/
theorem twoDupFirstFinish : SaveFinish 384#64 (fun _ => 22283) (fun _ => 22300) twoDupFirstRegs
    (fun _ b t => t.regs 1 = b) (fun vec _ _ _ r => r 0 = vec) (fun _ => True) := by
  save_finish savePart saveCode 120 twoDupFirstRegs

/-- The code finds the top element and asks for a block. -/
theorem twoDupSecond : SaveStart 416#64 1 1 22300 22381 22378 (fun vec _ r => r 0 = vec)
    (fun head n g => g 13 = head ∧ g 3 = word n) := by
  save_start 1 savePart saveCode 137 nullPart nullCode 7 416#64
    (fun r head n => put (put r 13 head) 3 (word n))

/-- The registers of the copy of the top element. -/
def twoDupSecondRegs (g : Nat → Word) (_ : Word) (n : Nat) (_ : Word) : Nat → Word :=
  put g 3 (word n)

/-- The copy of the top element starts. -/
theorem twoDupSecondHold : SaveHold 416#64 1 22381 22439 (fun _ => 22442)
    (fun head n g => g 13 = head ∧ g 3 = word n) twoDupSecondRegs (fun _ b t => t.regs 1 = b) := by
  save_hold 1 savePart saveCode 218 bytePart byteCode 0 416#64 twoDupSecondRegs

/-- The new block for the top element. -/
theorem twoDupSecondGot (p : Permissions) : GotCode p 22378 22381 := by
  got_code savePart saveCode 215 218

/-- The copy of the top element returns. -/
theorem twoDupSecondBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap
      (twoDupSecondRegs g (out + word (24 * count)) n) 22439 22442
      (fun b t => t.regs 1 = b) := by
  back_code savePart saveCode 276 279

/-- The copy of the top element is complete. -/
theorem twoDupSecondFinish : SaveFinish 416#64 (fun _ => 22442) (fun _ => 22459) twoDupSecondRegs
    (fun _ b t => t.regs 1 = b) (fun vec _ _ _ r => r 0 = vec) (fun _ => True) := by
  save_finish savePart saveCode 279 twoDupSecondRegs

end BtcLean.Impl.ISA.X86.Interpreter
