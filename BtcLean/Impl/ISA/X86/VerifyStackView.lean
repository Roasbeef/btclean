import BtcLean.Impl.ISA.X86.VerifyStackFinish
import BtcLean.Impl.ISA.X86.EvalPayloadFullItems
import BtcLean.Impl.ISA.X86.VerifyOutcome

/-!
  # The x86-64 verifier's nonempty main stack

  The verifier keeps the allocation capacity in its frame. The
  array and the occupied payloads are independent of that frame
  and of the optional status output.

  Checked claims:
  * The array avoids every original live span.
  * Template checks and publication preserve the capacity word, the occupied
    headers and every payload byte.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base sp fs canary ret array slot ptr : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {items rest : Items} {bytes : List UInt8} {f : Flags}
  {remaining : Word → Prop} {low code err witness : Word}

/-- A nonempty main stack has a header with independent depth and
capacity, and owns the current array and all payloads in push order. -/
structure MainStack (p : Permissions) (live : Word → Prop) (m : Memory)
    (sp array : Word) (capacity : Nat) (items : Items) : Prop where
  /-- There is a final item to test. -/
  nonempty : items ≠ []
  /-- The occupied prefix fits inside the array. -/
  fits : items.length ≤ capacity
  /-- The verifier's stack header contains its start, end and capacity. -/
  header : Output.Header m (sp + 1984#64) array (stackEnd array items)
    (array + word (24 * capacity))
  /-- The stack owns its entire array and its exact nonempty payloads. -/
  storage : Eval.Payload.Appended p live m array capacity items

/-- The allocation containing all headers is outside every caller span. -/
theorem MainStack.apart {a : Word} {n : Nat}
    (h : MainStack p live m sp array capacity items) (span : Span live a n) :
    DisjointRead a n array (24 * capacity) :=
  (h.storage.2.2.apart (prior items span)).flip

/-- The capacity needed by the final delete, the occupied slots
and all payload bytes survive a routed status decision. -/
theorem MainStack.routed (h : MainStack p live m sp array capacity items)
    (route : Routed m out sp err code) (slot : Status p sp err)
    (frame : Span live sp 2640) (status : err ≠ 0 → Span live err 4) :
    readLE out (sp + 2000#64) 8 = array + word (24 * capacity) ∧
      Contents out array items := by
  have cap := h.header.2.2
  rw [BitVec.add_assoc] at cap
  have region : Span live sp 2632 := by simpa using frame.field 0 2632 (by decide)
  refine ⟨?_, h.storage.1.after (headersOfReads ?_) (h.storage.2.1.protectedReads ?_)⟩
  · obtain ⟨_, _, same, spill⟩ := route
    have gap : DisjointRead sp 1968 (sp + 2000#64) 8 := by
      conv => arg 1; rw [← BitVec.add_zero sp]
      exact DisjointRead.atOffsets _ (dst := 0) (by decide)
    rw [spill _ _ gap, report_read slot _ _ _ _ (by decide), same]
    exact cap
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left _ h.fits)
    exact route.preserved _ _ ⟨(h.apart region).field i k bound,
      fun nz => (h.apart (status nz)).field i k bound⟩
  intro a k _ gap
  exact route.preserved _ _ ⟨gap _ _ region, fun nz => gap _ _ (status nz)⟩

end BtcLean.Impl.ISA.X86.Verify
