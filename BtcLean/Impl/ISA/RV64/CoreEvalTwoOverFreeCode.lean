import BtcLean.Impl.ISA.RV64.CoreEvalFreePart

/-!
  # The two releases of OP_2OVER on RV64

  Checked claims:
  * `twoOverFreeB` and `twoOverFreeA`: the code releases the two vectors and
    goes on with the count of the elements.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def freeRaw := isa_region coreRV64EvalScript 9242 44

private def freeCode := freeRaw.val

private def freeSlice : Slice := ⟨9242, freeCode, by decide +kernel, _, by decide +kernel,
  freeRaw.property⟩

/-- The release of the second copy. -/
theorem twoOverFreeB : FreeEnter (Freeing 9242 9258 [(20, third)]) 9258 9258 528#64
    [(20, third)] := by
  free_held freeSlice freeCode 0

/-- The release of the first copy. -/
theorem twoOverFreeA : FreeEnter (fun E _ _ => Reach E 9258 [(20, third)]) 3884 9280 504#64
    [(20, third)] := by
  free_read freeSlice freeCode 16 2 2

/-- The jump to the count of the elements. -/
theorem twoOverFreed : FreeBack 9280 3884 [(20, third)] := by
  rv_free_back freeSlice freeCode 38

end BtcLean.Impl.ISA.RV64.CoreEval
