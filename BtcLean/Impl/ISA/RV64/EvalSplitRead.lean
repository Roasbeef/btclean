import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceInsert
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceFinish

/-!
  # The first RV64 token read over an inherited stack

  Before reading a token the interpreter writes to two fields of
  its execution record and may write the error status. The live
  regions on the main stack exclude those outputs and both frames.

  Checked claims:
  * The existing vector and its elements survive initialization.
  * The new reader buffer is separate from every inherited item.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- A main stack may contain earlier items when an interpreter begins.
The two output fields lie in storage already reserved by the caller. -/
structure Inherited (p : Permissions) (live : Word → Prop) (m : Memory)
    (r : Nat → Word) (items : Items) (array : Word) (count : Nat) : Prop where
  /-- The preceding script left at least one item. -/
  pos : 0 < items.length
  /-- All occupied slots fit the allocation. -/
  fits : items.length ≤ count
  /-- The actual stack header describes this occupied prefix. -/
  header : Output.Header m (r 10) array (array + word (24 * items.length))
    (array + word (24 * count))
  /-- Headers and payloads have distinct owned storage. -/
  contents : Appended p live m array count items
  /-- The position field in the execution record is live. -/
  position : Span live (r 15 + 36) 4
  /-- The initialization marker is live. -/
  marker : Span live (r 15 + 33) 1

/-- Reading an opcode preserves the incoming main stack, including
every occupied slot and payload, even if the read needs no allocation. -/
theorem Inherited.afterRead
    (h : Inherited p live m r items array count)
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (frame : AfterRead r m heap sp) (keep : Kept (protect live items array count) sp heap out) :
    Inherited p live out r items array count := by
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

/-- The reader preserves all inherited storage and returns a fresh
allocation separate from the occupied header array and its payloads. -/
theorem Inherited.read
    (h : Inherited p live m r items array count)
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (frame : AfterRead r m heap sp) (keep : Kept (protect live items array count) sp heap out)
    (fresh : Heap.Fresh (protect live items array count) p.readable p.writable 0 0 buf cap) :
    Store p live out (r 10) items array count buf cap := by
  have retained := h.afterRead copy frame keep
  exact ⟨retained.pos, retained.fits, retained.header, retained.contents, fresh⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
