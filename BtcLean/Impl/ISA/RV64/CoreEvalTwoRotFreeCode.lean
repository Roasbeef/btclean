import BtcLean.Impl.ISA.RV64.CoreEvalFreePart

/-!
  # The two releases of OP_2ROT on RV64

  Checked claims:
  * `twoRotFreeB` and `twoRotFreeA`: the code releases the two vectors and
    goes on with the count of the elements.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def freeRaw := isa_region coreRV64EvalScript 10336 46

private def freeCode := freeRaw.val

private def freeSlice : Slice := ⟨10336, freeCode, by decide +kernel, _, by decide +kernel,
  freeRaw.property⟩

/-- The release of the second copy. -/
theorem twoRotFreeB : FreeEnter (Freeing 10336 10352 [(20, third)]) 10352 10352 576#64
    [(20, third)] := by
  free_held freeSlice freeCode 0

/-- The release of the first copy. -/
theorem twoRotFreeA : FreeEnter (fun E _ _ => Reach E 10352 [(20, third)]) 3884 10376 552#64
    [(20, third)] := by
  free_read freeSlice freeCode 16 2 2

/-- The jump to the count of the elements. -/
theorem twoRotFreed : FreeBack 10376 3884 [(20, third)] := by
  rv_free_back freeSlice freeCode 40

end BtcLean.Impl.ISA.RV64.CoreEval
