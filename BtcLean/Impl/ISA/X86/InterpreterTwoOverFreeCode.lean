import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The release of the two vectors of OP_2OVER on x86-64

  At the end OP_2OVER releases the vectors in the frame.

  Checked claims:
  * The machine steps before and after each release.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def freeRaw := isa_region coreAMD64EvalScript 15587 54
private def freeCode := freeRaw.val
private def freePart : Slice := ⟨15587, freeCode, _, by decide +kernel, freeRaw.property⟩

/-- The code releases the second vector unless it is empty. -/
theorem twoOverSecondFree : FreeStart 576#64 (fun n => if n = 0 then 15605 else 15587) 15605 15605
    (fun t n r => n ≠ 0 → r 3 = t) := by
  free_first freePart freeCode 0

/-- The code after that. -/
theorem twoOverSecondFreed : FreeBack 15605 15605 := fun _ _ _ _ _ _ _ top =>
  ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, fun _ _ => rfl, rfl⟩

/-- The code releases the first vector unless it is empty. -/
theorem twoOverFirstFree : FreeStart 544#64 (fun _ => 15605) 15636 638 (fun _ _ _ => True) := by
  free_start freePart freeCode 18

/-- The code after that. -/
theorem twoOverFirstFreed : FreeBack 15636 638 := by
  free_back freePart freeCode 49

end BtcLean.Impl.ISA.X86.Interpreter
