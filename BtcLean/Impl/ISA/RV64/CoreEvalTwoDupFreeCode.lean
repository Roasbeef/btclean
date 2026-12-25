import BtcLean.Impl.ISA.RV64.CoreEvalFreePart

/-!
  # The two releases of OP_2DUP on RV64

  Checked claims:
  * `twoDupFreeB` and `twoDupFreeA`: the code releases the two vectors and
    goes on with the count of the elements.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def freeRaw := isa_region coreRV64EvalScript 8064 38

private def freeCode := freeRaw.val

private def freeSlice : Slice := ⟨8064, freeCode, by decide +kernel, _, by decide +kernel,
  freeRaw.property⟩

/-- The release of the copy of the top element. -/
theorem twoDupFreeB : FreeEnter (Freeing 8064 8078 [(20, third)]) 8078 8078 408#64
    [(20, third)] := by
  free_held freeSlice freeCode 0

/-- The release of the copy of the element below it. -/
theorem twoDupFreeA : FreeEnter (fun E _ _ => Reach E 8078 [(20, third)]) 3884 8098 384#64
    [(20, third)] := by
  free_read freeSlice freeCode 14 2 2

/-- The jump to the count of the elements. -/
theorem twoDupFreed : FreeBack 8098 3884 [(20, third)] := by
  rv_free_back freeSlice freeCode 34

end BtcLean.Impl.ISA.RV64.CoreEval
