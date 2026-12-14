import BtcLean.Impl.ISA.RV64.EvalHashResult
import BtcLean.Impl.ISA.RV64.EvalSplitRead

/-!
  # Live caller data across the RV64 digest fill

  The local header occupies 24 bytes of the interpreter frame.
  The other writes are confined to a fresh 20-byte payload.

  Checked claims:
  * Every caller read disjoint from the header survives.
  * The live stack retains its header, allocation and item bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Hash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Payload.Sequence (Inherited protect protectSpan)

variable {p : Permissions} {live : Word → Prop} {before m : Memory}
  {r : Nat → Word} {sp buf array : Word} {items : StackItems.Items} {count : Nat}

/-- In the protected set, the header accounts for every changed byte
from the handler entry through publication of the new end pointer. -/
theorem retained
    (space : Heap.Fresh (protect live items array count) p.readable p.writable 0 0 buf 20)
    (frame : Scan.Framed before m (sp + 816#64) 24)
    {a : Word} {n : Nat} (held : Span (protect live items array count) a n)
    (gap : DisjointRead (sp + 816#64) 24 a n) :
    readLE (published m sp buf) a n = readLE before a n :=
  (outside m gap (space.apart held)).trans (frame _ _ gap)

/-- Every active slot, payload and stack pointer remains available
after the digest vector has been filled. -/
theorem storage (stack : Inherited p live before r items array count)
    (space : Heap.Fresh (protect live items array count) p.readable p.writable 0 0 buf 20)
    (frame : Scan.Framed before m (sp + 816#64) 24)
    (temp : Span live (sp + 816#64) 24)
    (header : Span live (r 10) 24) (apart : DisjointRead (sp + 816#64) 24 (r 10) 24) :
    Inherited p live (published m sp buf) r items array count := by
  obtain ⟨contents, owned, slots⟩ := stack.contents
  refine ⟨stack.pos, stack.fits, stack.header.after ?_,
    ⟨contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩,
    stack.position, stack.marker⟩
  · intro i hi
    exact retained space frame (protectSpan (header.field i 8 hi)) (apart.field i 8 hi)
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left 24 stack.fits)
    exact retained space frame ((StackItems.regionSpan _ slots.2.1.1).field i k bound)
      ((slots.apart (StackItems.prior _ temp)).flip.field i k bound)
  intro a k held gap
  exact retained space frame (held.mono fun _ h => .inl h) (gap _ _ temp)

end BtcLean.Impl.ISA.RV64.Eval.Hash
