import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The two copies of OP_2ROT on x86-64

  OP_2ROT first copies the two lowest of six elements to vectors in the
  frame.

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

private def enterRaw := isa_region coreAMD64EvalScript 5310 68
private def enterCode := enterRaw.val
private def enterPart : Slice := ⟨5310, enterCode, _, by decide +kernel, enterRaw.property⟩

private def saveRaw := isa_region coreAMD64EvalScript 20902 372
private def saveCode := saveRaw.val
private def savePart : Slice := ⟨20902, saveCode, _, by decide +kernel, saveRaw.property⟩

private def nullRaw := isa_region coreAMD64EvalScript 21842 7
private def nullCode := nullRaw.val
private def nullPart : Slice := ⟨21842, nullCode, _, by decide +kernel, nullRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 21960 16
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨21960, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- OP_2ROT finds fewer than six elements. -/
theorem twoRotFew : FewCode 5310 10637 5 := by
  few_code 5 enterPart enterCode 0

/-- The code finds the sixth element and asks for a block. -/
theorem twoRotFirst : SaveStart 608#64 6 6 5310 20965 20962 (fun _ _ _ => True)
    (fun head n g => g 3 = head ∧ g 13 = word n) := by
  save_first 6 5 enterPart enterCode savePart saveCode 0 savePart saveCode 197 608#64
    (fun r head n => put (put r 3 head) 13 (word n))

/-- The registers of the copy of the sixth element. -/
def twoRotFirstRegs (g : Nat → Word) (_ : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put g 13 (b + word n)) 3 (word n)

/-- The copy of the sixth element starts. -/
theorem twoRotFirstHold : SaveHold 608#64 6 20965 21018 (fun _ => 21021)
    (fun head n g => g 3 = head ∧ g 13 = word n) twoRotFirstRegs (fun _ b t => t.regs 1 = b) := by
  save_hold 6 savePart saveCode 63 savePart saveCode 204 608#64 twoRotFirstRegs

/-- The new block for the sixth element. -/
theorem twoRotFirstGot (p : Permissions) : GotCode p 20962 20965 := by
  got_code savePart saveCode 60 63

/-- The copy of the sixth element returns. -/
theorem twoRotFirstBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap
      (twoRotFirstRegs g (out + word (24 * count)) n) 21018 21021
      (fun b t => t.regs 1 = b) := by
  back_code savePart saveCode 116 119

/-- The copy of the sixth element is complete. -/
theorem twoRotFirstFinish : SaveFinish 608#64 (fun _ => 21021) (fun _ => 21048) twoRotFirstRegs
    (fun _ b t => t.regs 1 = b) (fun vec _ _ _ r => r 0 = vec ∧ r 6 = 12297829382473034411#64)
      (fun _ => True) := by
  save_finish savePart saveCode 119 twoRotFirstRegs

/-- The code finds the fifth element and asks for a block. -/
theorem twoRotSecond : SaveStart 640#64 5 5 21048 21180 21177
    (fun vec _ r => r 0 = vec ∧ r 6 = 12297829382473034411#64)
    (fun head n g => g 3 = head ∧ g 13 = word n) := by
  save_next 5 savePart saveCode 146 nullPart nullCode 0 640#64
    (fun r head n => put (put r 3 head) 13 (word n))

/-- The registers of the copy of the fifth element. -/
def twoRotSecondRegs (g : Nat → Word) (_ : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put g 13 (b + word n)) 3 (word n)

/-- The copy of the fifth element starts. -/
theorem twoRotSecondHold : SaveHold 640#64 5 21180 21237 (fun _ => 21240)
    (fun head n g => g 3 = head ∧ g 13 = word n) twoRotSecondRegs (fun _ b t => t.regs 1 = b) := by
  save_hold 5 savePart saveCode 278 bytePart byteCode 0 640#64 twoRotSecondRegs

/-- The new block for the fifth element. -/
theorem twoRotSecondGot (p : Permissions) : GotCode p 21177 21180 := by
  got_code savePart saveCode 275 278

/-- The copy of the fifth element returns. -/
theorem twoRotSecondBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap
      (twoRotSecondRegs g (out + word (24 * count)) n) 21237 21240
      (fun b t => t.regs 1 = b) := by
  back_code savePart saveCode 335 338

/-- The copy of the fifth element is complete. -/
theorem twoRotSecondFinish : SaveFinish 640#64 (fun _ => 21240) (fun _ => 21261) twoRotSecondRegs
    (fun _ b t => t.regs 1 = b) (fun vec _ _ _ r => r 0 = vec ∧ r 16 = 0#64 ∧ r 17 = 0#64)
      (fun _ => True) := by
  save_finish savePart saveCode 338 twoRotSecondRegs

end BtcLean.Impl.ISA.X86.Interpreter
