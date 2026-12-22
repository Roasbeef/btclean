import BtcLean.Impl.ISA.RV64.EvalInitialPublished
import BtcLean.Impl.ISA.RV64.EvalSplitRead

/-!
  # The mixed RV64 stack inherited by the locking script

  Checked claims:
  * Initializing and reading an opcode preserves every inherited slot.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {base sp guard canary array a : Word}
  {r : Nat → Word} {m heap out : Memory} {count n k : Nat} {items : Items}

/-- A main stack may contain earlier items when an interpreter begins.
The two output fields lie in storage already reserved by the caller. -/
structure Incoming (p : Permissions) (live : Word → Prop) (m : Memory)
    (r : Nat → Word) (items : Items) (array : Word) (count : Nat) : Prop where
  /-- The preceding script left at least one item. -/
  pos : 0 < items.length
  /-- All occupied slots fit the allocation. -/
  fits : items.length ≤ count
  /-- The actual stack header describes this occupied prefix. -/
  header : Output.Header m (r 10) array (array + word (24 * items.length))
    (array + word (24 * count))
  /-- The headers, nonempty item buffers and caller are disjoint. -/
  contents : Initial.Entries p live m array count items
  /-- The position field in the execution record is live. -/
  position : Span live (r 15 + 36) 4
  /-- The initialization marker is live. -/
  marker : Span live (r 15 + 33) 1

/-- Reading an opcode preserves the incoming main stack, including
every occupied slot and payload, even if the read needs no allocation. -/
theorem Incoming.afterRead
    (h : Incoming p live m r items array count)
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (frame : AfterRead r m heap sp) (keep : Kept (protect live items array count) sp heap out) :
    Incoming p live out r items array count := by
  obtain ⟨contents, owned, slots⟩ := h.contents
  have child := copy.copy.frame
  have parent := copy.reserved.frame
  have stack := copy.copy.stackVec
  have same (a : Word) (k : Nat) (span : Span (protect live items array count) a k)
      (gap : ∀ b n, Span live b n → DisjointRead b n a k) : readLE out a k = readLE m a k :=
    (keep.external span (gap _ _ child) (gap _ _ parent)).trans
      ((frame _ _ (gap _ _ child) (gap _ _ parent)).trans
        (pending_read _ ⟨gap _ _ h.position, gap _ _ h.marker,
          fun nz => gap _ _ (copy.reserved.status nz).1⟩))
  refine ⟨h.pos, h.fits, keep.header (protectSpan stack.1) stack.2.2.2.2
    copy.reserved.away.flip (h.header.after ?_),
    ⟨contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩,
    h.position, h.marker⟩
  · intro i hi
    exact (frame _ _ (stack.2.2.2.2.field i 8 hi) (copy.reserved.away.flip.field i 8 hi)).trans
      (pending_read _ (copy.separate.field i 8 hi))
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left 24 h.fits)
    exact same _ _ ((StackItems.regionSpan _ slots.2.1.1).field _ _ bound)
      fun _ _ span => (slots.apart (StackItems.prior _ span)).flip.field _ _ bound
  exact fun _ _ span => same _ _ (span.mono fun _ hx => .inl hx)

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
