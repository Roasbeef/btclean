import BtcLean.Impl.ISA.RV64.CoreEvalFreePart

/-!
  # The three releases of OP_3DUP on RV64

  Checked claims:
  * `threeDupFreeC`, `threeDupFreeB` and `threeDupFreeA`: the code releases
    the vectors and goes on with the count of the elements.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def freeRaw := isa_region coreRV64EvalScript 9832 56

private def freeCode := freeRaw.val

private def freeSlice : Slice := ⟨9832, freeCode, by decide +kernel, _, by decide +kernel,
  freeRaw.property⟩

/-- The release of the third copy. -/
theorem threeDupFreeC : FreeEnter (Freeing 9832 9846 [(20, third)]) 9846 9846 480#64
    [(20, third)] := by
  free_held freeSlice freeCode 0

/-- The release of the second copy. -/
theorem threeDupFreeB : FreeEnter (fun E _ _ => Reach E 9846 [(20, third)]) 9862 9862 456#64
    [(20, third)] := by
  free_read freeSlice freeCode 14 1 2

/-- The release of the first copy. -/
theorem threeDupFreeA : FreeEnter (fun E _ _ => Reach E 9862 [(20, third)]) 3884 9882 432#64
    [(20, third)] := by
  free_read freeSlice freeCode 30 2 2

/-- The jump to the count of the elements. -/
theorem threeDupFreed : FreeBack 9882 3884 [(20, third)] := by
  rv_free_back freeSlice freeCode 50

end BtcLean.Impl.ISA.RV64.CoreEval
