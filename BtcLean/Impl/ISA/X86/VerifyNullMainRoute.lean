import BtcLean.Impl.ISA.X86.VerifyNullMainRelease
import BtcLean.Impl.ISA.X86.VerifyStackOutcome

/-!
  # Keeping the x86-64 active array through verifier cleanup

  The error store and saved-vector spills leave the original
  signature and key in place, with a null third pointer.

  Checked claims:
  * The array capacity, headers and key survive the cleanup route.
  * The third slot still requires no release.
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
  {base sp fs canary ret array slot ptr stop address : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {rest : Items} {bytes others : List UInt8}

variable {code : Word}

/-- The null signature, key, unallocated result and array limit
survive the status store and saved-stack cleanup. -/
theorem Routed.beforeMiddleNull
    (h : Routed m out sp (r 9) code)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (frame : Span live sp 2632)
    (limit : readLE m (sp + 2000#64) 8 = array + word (24 * capacity))
    (storage : Eval.Payload.Initial.Entries p live m array capacity [(0, []), (address, bytes)])
    (room : 3 ≤ capacity) (empty : readLE m (array + 48) 8 = 0) :
    readLE out (sp + 2000#64) 8 = array + word (24 * capacity) ∧
      Eval.Payload.Initial.Entries p live out array capacity [(0, []), (address, bytes)] ∧
      readLE out (array + 48) 8 = 0 := by
  obtain ⟨data, owned, slots⟩ := storage
  have same (i k : Nat) (fit : i + k ≤ 24 * capacity) :
      readLE out (array + word i) k = readLE m (array + word i) k :=
    h.preserved _ _ ⟨(slots.apart (prior _ frame)).flip.field i k fit,
      fun nz => (slots.apart (prior _ (keep nz))).flip.field i k fit⟩
  refine ⟨?_, ⟨data.after (headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩,
    (same 48 8 (by omega)).trans empty⟩
  · obtain ⟨_, _, cap, spill⟩ := h
    have gap : DisjointRead sp 1968 (sp + 2000#64) 8 := by
      simpa using DisjointRead.atOffsets sp (dst := 0) (src := 2000)
        (width := 1968) (count := 8) (by decide)
    rw [spill _ _ gap, report_read slot _ _ _ _ (by decide), cap, limit]
  · intro i k fit
    exact same _ _ (by simp at fit; omega)
  intro a k _ gap
  exact h.preserved _ _ ⟨gap _ _ frame, fun nz => gap _ _ (keep nz)⟩

end BtcLean.Impl.ISA.X86.Verify
