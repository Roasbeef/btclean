import BtcLean.Impl.ISA.RV64.EvalDupFrame
import BtcLean.Impl.ISA.RV64.EvalInitialDupSetup

/-!
  # Keeping a mixed stack across the OP_DUP temporary

  Checked claims:
  * The temporary cannot change any existing slot or payload.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array : Word} {r : Nat → Word} {m : Memory}
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
variable {live : Word → Prop}
open Payload.Sequence (Incoming protect protectSpan)
variable {data guard canary : Word}
variable {heap out : Memory} {items : StackItems.Items} {count : Nat}

/-- The temporary is inside the caller's frame. Its stores cannot
change the occupied array, its payload bytes or the stack header. -/
theorem incomingAfter (copy : Eval.Copy.Site p live m r base sp guard canary)
    (h : Incoming p live heap r items array count)
    (kept : Heap.Preserved (protect live items array count) (sp + 648) 24 heap out) :
    Incoming p live out r items array count := by
  obtain ⟨contents, owned, slots⟩ := h.contents
  have gap := copy.reserved.frame.field 648 24 (by decide)
  have object := copy.reserved.away.flip.storeField 648 24 (by decide)
  have data := owned.protectedReads (out := out) (m := heap) fun _ _ span apart =>
    kept _ _ (span.mono fun _ hx => .inl hx) (apart _ _ gap)
  refine ⟨h.pos, h.fits, h.header.after ?_,
    ⟨contents.after (StackItems.headersOfReads ?_) data, owned, slots⟩, h.position, h.marker⟩
  · intro i hi
    exact kept _ _ (protectSpan (copy.copy.stackVec.1.field i 8 hi)) (object.field i 8 hi)
  intro i k fit
  have bound := fit.trans (Nat.mul_le_mul_left 24 h.fits)
  exact kept _ _ ((StackItems.regionSpan _ slots.2.1.1).field _ _ bound)
    ((slots.apart (StackItems.prior _ gap)).flip.field _ _ bound)

end BtcLean.Impl.ISA.RV64.Eval.Dup
