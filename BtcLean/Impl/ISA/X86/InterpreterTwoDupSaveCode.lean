import BtcLean.Impl.ISA.X86.InterpreterCopySteps
import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.X86.InterpreterExits

/-!
  # The two copies of OP_2DUP on x86-64

  OP_2DUP first copies the top two elements to vectors in the frame.

  Checked claims:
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

theorem twoDupFirst : SaveStart 384#64 2 2 4015 22223 22220 (fun _ _ => True)
    (fun head n g => g 3 = head ∧ g 13 = word n) := by
  intro p m fs sp vec out head a r f n count cap b _ top frame _ at_ h0 h1 short
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, rd, wr, far, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count + 2) (k := 1) (by omega) (by decide)
  have ended := end_of (k := 2) at_
  have start := back_from (k := 2) at_
  have elements := elementCount (count := count + 2) (by omega)
  have found := indexInside (count := count + 2) (j := 2) (by omega) (by decide) (by omega)
  rw [show (0#64 - word 2) = 18446744073709551614#64 by decide] at found
  simp only [show word (24 * 2) = 48#64 from rfl] at ended start
  have R := rd count 2 (by decide) fits
  have D := far count 2 (by decide) fits
  rw [← at_] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  refine enterSlice enterPart enterCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test,
    show ¬count + 2 ≤ 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  x86_steps 2 code ex room [Counts.span, Counts.distance, test, elements, found,
    show ¬count + 2 ≤ 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  have full := linked.write (v := out + word (24 * (count + 2))) (room.store 56#64 8 (by decide))
  refine enterSlice savePart saveCode 0 full rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, start, h0, h1, foreignField D, foreignFirst D, Counts.distance]
  request_code code ex room linked top frame short (put (put r 3 head) 13 (word n))
    (put (put r 3 head) 13 (word n)) nullPart nullCode 0
    (List.forall_mem_cons.mpr ⟨room.store 56#64 8 (by decide),
      List.forall_mem_singleton.mpr (room.store 384#64 24 (by decide))⟩)

/-- The registers of the first copy. -/
def twoDupFirstRegs (g : Nat → Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put g 13 (b + word n)) 3 (word n)

theorem twoDupFirstHold : SaveHold 384#64 2 22223 22280 22283
    (fun head n g => g 3 = head ∧ g 13 = word n) twoDupFirstRegs := by
  save_hold 2 savePart saveCode 60 bytePart byteCode 16 384#64 twoDupFirstRegs

theorem twoDupFirstGot (p : Permissions) : GotCode p 22220 22223 := by
  got_code savePart saveCode 57 60

theorem twoDupFirstBack (p : Permissions) (g : Nat → Word) (n : Nat) :
    BackCode p (twoDupFirstRegs g n) 22280 22283 id := by
  back_code savePart saveCode 117 120

theorem twoDupFirstFinish : SaveFinish 384#64 22283 22300 twoDupFirstRegs := by
  save_finish savePart saveCode 120 twoDupFirstRegs

/-- The registers of the second copy. -/
def twoDupSecondRegs (g : Nat → Word) (n : Nat) (_ : Word) : Nat → Word := put g 3 (word n)

theorem twoDupSecond : SaveStart 416#64 1 1 22300 22381 22378 (fun vec r => r 0 = vec)
    (fun head n g => g 13 = head ∧ g 3 = word n) := by
  save_start 1 savePart saveCode 137 nullPart nullCode 7 416#64
    (fun r head n => put (put r 13 head) 3 (word n))

theorem twoDupSecondHold : SaveHold 416#64 1 22381 22439 22442
    (fun head n g => g 13 = head ∧ g 3 = word n) twoDupSecondRegs := by
  save_hold 1 savePart saveCode 218 bytePart byteCode 0 416#64 twoDupSecondRegs

theorem twoDupSecondGot (p : Permissions) : GotCode p 22378 22381 := by
  got_code savePart saveCode 215 218

theorem twoDupSecondBack (p : Permissions) (g : Nat → Word) (n : Nat) :
    BackCode p (twoDupSecondRegs g n) 22439 22442 id := by
  back_code savePart saveCode 276 279

theorem twoDupSecondFinish : SaveFinish 416#64 22442 22459 twoDupSecondRegs := by
  save_finish savePart saveCode 279 twoDupSecondRegs

end BtcLean.Impl.ISA.X86.Interpreter
