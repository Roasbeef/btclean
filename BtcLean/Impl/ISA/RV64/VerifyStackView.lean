import BtcLean.Impl.ISA.RV64.VerifyStackFinish
import BtcLean.Impl.ISA.RV64.VerifyPairDecision
import BtcLean.Impl.ISA.Core.StackItemsRelease

/-!
  # Preserving a nonempty RV64 main stack across verdict writes

  At the end of EvalScript the full live set protects the
  verifier, its temporary writes and the status slot. Restrict it
  to the caller's remaining bytes only after the template checks.

  Checked claims:
  * The array and every payload survive the template paths and
    the separate status store.
  * Preparing the next interpreter leaves all stack items intact.
  * Restricting the caller's live set preserves all stack ownership.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {m heap : Memory} {remaining : Word → Prop} {items : Items}
  {low code : Word} {regs : Nat → Word}

/-- The stack header in VerifyScript, its whole allocation and the
occupied prefix in push order, all in one memory. -/
structure MainStack (p : Permissions) (live : Word → Prop) (m : Memory)
    (sp array : Word) (capacity : Nat) (items : Items) : Prop where
  /-- The main stack has an item to test. -/
  nonempty : items ≠ []
  /-- Every occupied header fits inside the array. -/
  fits : items.length ≤ capacity
  /-- The caller's header distinguishes the end from the capacity. -/
  header : Output.Header m (sp + 56) array (stackEnd array items)
    (array + word (24 * capacity))
  /-- The header array is separate from caller data and every payload. -/
  slots : Heap.Fresh (withItems live items) p.readable p.writable 0 0 array (24 * capacity)
  /-- Every item has a separate nonempty buffer. -/
  owned : Owned live p.readable p.writable items
  /-- The occupied headers address precisely those buffers. -/
  entries : Contents m array items

/-- The outer array cannot overlap any original live range. -/
theorem MainStack.apart {a : Word} {n : Nat}
    (h : MainStack p live m sp array capacity items) (span : Span live a n) :
    DisjointRead a n array (24 * capacity) :=
  (h.slots.apart (prior items span)).flip

/-- Removing ranges from the caller's live set retains each allocation. -/
theorem MainStack.restrict (h : MainStack p live m sp array capacity items)
    (sub : ∀ x, remaining x → live x) : MainStack p remaining m sp array capacity items :=
  { h with slots := restrictFresh h.slots (fun _ => StackItems.mono sub)
           owned := h.owned.restrict sub }

private theorem MainStack.after (h : MainStack p live m sp array capacity items)
    (frame : Keeps sp 56 104 m heap)
    (outside : ∀ a n, (∀ b k, Span live b k → DisjointRead b k a n) →
      readLE heap a n = readLE m a n) :
    MainStack p live heap sp array capacity items := by
  have finish := h.header.2.1
  have endAt := h.header.2.2
  rw [BitVec.add_assoc] at finish endAt
  refine { h with
    header := ⟨(frame 56 (by decide) (by decide)).trans h.header.1, ?_, ?_⟩
    entries := h.entries.after (headersOfReads ?_)
      (h.owned.protectedReads fun a n _ gap => outside a n gap) }
  · rw [BitVec.add_assoc]
    exact (frame 64 (by decide) (by decide)).trans finish
  · rw [BitVec.add_assoc]
    exact (frame 72 (by decide) (by decide)).trans endAt
  intro i k fit
  exact outside _ _ fun _ _ span => (h.apart span).field i k (fit.trans
    (Nat.mul_le_mul_left _ h.fits))

/-- The fills and flag write before the second interpreter call
preserve the allocated slots, their payloads and the outer vector. -/
theorem MainStack.written (h : MainStack p live m sp array capacity items)
    (change : Written r sp canary m heap)
    (frame : Span live sp 720) (inside : Span live (child sp) 1744)
    (status : r 15 ≠ 0 → Span live (r 15) 4) :
    MainStack p live heap sp array capacity items :=
  h.after change.2.1 fun a n gap =>
    change.1 a n ⟨gap _ _ frame, gap _ _ inside, fun nz => gap _ _ (status nz)⟩

/-- The template path writes only to the verifier's private frame
and its scratch area, leaving the whole main stack intact. -/
theorem MainStack.routed (h : MainStack p live m sp array capacity items)
    (change : Routed sp low m heap) (frame : Span live sp 128) (scratch : Span live low 120) :
    MainStack p live heap sp array capacity items :=
  h.after change.1 fun a n gap => change.2.2.1 a n (gap _ _ frame) (gap _ _ scratch)

/-- The optional status store preserves the outer stack and every
reachable element, including all of the payload bytes. -/
theorem MainStack.reported (h : MainStack p live m sp array capacity items)
    (slot : StatusSlot p live sp guard array (r 15)) :
    MainStack p live (report m (r 15) code) sp array capacity items := by
  have frame := keeps_report (lo := 56) m code (fun nz => (slot nz).2.2.1)
  apply h.after (fun off lo hi => frame off lo (by omega))
  intro a n gap
  by_cases absent : r 15 = 0
  · rw [report, ite_eq_left absent]
  rw [report, ite_eq_right absent, (gap _ _ (slot absent).2.1).read_store]

end BtcLean.Impl.ISA.RV64.Verify
