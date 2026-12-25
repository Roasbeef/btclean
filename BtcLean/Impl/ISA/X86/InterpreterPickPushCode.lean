import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The push of OP_PICK and OP_ROLL on x86-64

  Both opcodes push the vector in the frame. A full stack grows through a
  call. At the end the handler releases the vector.

  Checked claims:
  * The machine steps of each part of the push.
  * The machine steps before and after the release.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def pushRaw := isa_region coreAMD64EvalScript 13098 209
private def pushCode := pushRaw.val
private def pushPart : Slice := ⟨13098, pushCode, _, by decide +kernel, pushRaw.property⟩

private def growRaw := isa_region coreAMD64EvalScript 13314 50
private def growCode := growRaw.val
private def growPart : Slice := ⟨13314, growCode, _, by decide +kernel, growRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 13573 46
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨13573, byteCode, _, by decide +kernel, byteRaw.property⟩

/-- The code compares the end of the stack with the end of its block. -/
theorem pickSecond : PushStart 800#64 (fun _ => 13098) 13179 13176 13346
    (fun _ place _ _ r => r 13 = place) (fun _ _ => True)
    (fun place n _ g => g 13 = place ∧ g 14 = word n) := by
  push_start 3 pushPart pushCode 0 growPart growCode 7 growPart growCode 0
    (fun r sp _ => put r 3 (sp + 800#64)) (fun r _ _ n => put r 14 (word n))
    (fun r sp _ n => put (put r 14 (word n)) 3 (sp + 800#64))

/-- The registers of the push. -/
def pickSecondRegs (g : Nat → Word) (t : Word) (n : Nat) (_ : Word) : Nat → Word :=
  put (put g 3 t) 14 (word n)

/-- The copy of the vector starts. -/
theorem pickSecondHold : PushHold 800#64 13179 13241 (fun n => if n = 0 then 13575 else 13247)
    (fun place n _ g => g 13 = place ∧ g 14 = word n) pickSecondRegs
    (fun n b t => t.regs 1 = b + word n) := by
  push_hold pushPart pushCode 81 bytePart byteCode 0 pickSecondRegs

/-- The new block for the vector. -/
theorem pickSecondGot (p : Permissions) : GotCode p 13176 13179 := by
  got_code pushPart pushCode 78 81

/-- The copy of the vector returns. -/
theorem pickSecondBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (t : Word) (n : Nat) (some : 1 < n) : BackCode p fs sp vec out count cap
      (pickSecondRegs g t n) 13241 (if n = 0 then 13575 else 13247)
      (fun b t => t.regs 1 = b + word n) := by
  rw [ite_eq_right (show ¬n = 0 by omega)]
  intro m b r f body top kept block
  have q14 : r 14 = word n := kept 14 (by decide)
  refine enterSlice pushPart pushCode 143 body.linked rfl (by decide) fun code ex => ?_
  x86_block code 149
  x86_norm [block, q14]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simpa [calleeSaved, put_apply] using kept, rfl⟩, rfl⟩

/-- The vector is on the stack. -/
theorem pickSecondFinish : PushFinish (fun n => if n = 0 then 13575 else 13247)
    (fun n => if n = 0 then 638 else 13284) (fun place n _ g => g 13 = place ∧ g 14 = word n)
    pickSecondRegs (fun n b t => t.regs 1 = b + word n)
    (fun _ t n r => n ≠ 0 → r 3 = t) := by
  intro n
  rcases eq_or_ne n 0 with rfl | zero
  · push_empty bytePart byteCode 2 21 pickSecondRegs growPart growCode 39
  · simp only [zero, ↓reduceIte]
    push_finish 3 pushPart pushCode 149 pickSecondRegs

/-- The vector is on a larger stack. -/
theorem pickSecondGrown : PushGrown 800#64 13346 (fun n => if n = 0 then 638 else 13284)
    (fun _ _ => True) (fun _ t n r => n ≠ 0 → r 3 = t) := by
  push_grown_last growPart growCode 32

/-- The code releases the vector unless it is empty. -/
theorem pickFree : FreeStart 800#64 (fun n => if n = 0 then 638 else 13284) 13302 638
    (fun t n r => n ≠ 0 → r 3 = t) := by
  free_first pushPart pushCode 186

/-- The code after that. -/
theorem pickFreed : FreeBack 13302 638 := by
  free_back pushPart pushCode 204

end BtcLean.Impl.ISA.X86.Interpreter
