import BtcLean.Impl.ISA.RV64.EvalHashPreserve
import BtcLean.Impl.ISA.RV64.EvalInitialInherited

/-!
  # Framing vectors with null slots

  Checked claims:
  * A disjoint framed update preserves every header and allocated byte.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
variable {p : Permissions} {live : Word → Prop} {m out : Memory} {r : Nat → Word}
  {area array : Word} {items : StackItems.Items} {count n : Nat}

/-- A caller-local write disjoint from the stack header cannot
alter the stack entries or the owned allocations they describe. -/
theorem Incoming.afterFrame (stack : Incoming p live m r items array count)
    (frame : Scan.Framed m out area n) (localSpan : Span live area n)
    (gap : DisjointRead area n (r 10) 24) :
    Incoming p live out r items array count := by
  obtain ⟨contents, owned, slots⟩ := stack.contents
  refine ⟨stack.pos, stack.fits, stack.header.after ?_,
    ⟨contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩,
    stack.position, stack.marker⟩
  · intro i hi
    exact frame _ _ (gap.field i 8 hi)
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left 24 stack.fits)
    exact frame _ _ ((slots.apart (StackItems.prior _ localSpan)).flip.field i k bound)
  intro a k _ apart
  exact frame _ _ (apart _ _ localSpan)

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
