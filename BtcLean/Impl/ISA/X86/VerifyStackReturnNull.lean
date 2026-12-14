import BtcLean.Impl.ISA.X86.VerifyStackPairNull
import BtcLean.Impl.ISA.X86.VerifyStackOutcome

/-!
  # Delivering the x86-64 verdict with a null top vector

  The preserved pair is nonempty in each slot. The empty result
  contributes to the occupied end only. The routed caller already
  holds the published status and the final destructor retains it.

  Checked claims:
  * A two-item prefix with a null third slot returns the actual
    verdict and status to the verifier's caller.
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

/-- The two ordinary items and the unallocated final slot remain
in memory at destructor entry, along with the full array limit. -/
theorem Routed.beforeNull
    (h : Routed m out sp (r 9) code)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (frame : Span live sp 2632)
    (limit : readLE m (sp + 2000#64) 8 = array + word (24 * capacity))
    (storage : Eval.Payload.Appended p live m array capacity [(ptr, bytes), (address, others)])
    (room : 3 ≤ capacity) (empty : readLE m (array + 48) 8 = 0) :
    readLE out (sp + 2000#64) 8 = array + word (24 * capacity) ∧
      Eval.Payload.Appended p live out array capacity [(ptr, bytes), (address, others)] ∧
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

/-- A null top needs no payload request. Both older payloads
and the array are released, and the real RET delivers the
saved verdict, status and caller frame. -/
theorem returnPairNull
    (env : Cleanup p live base sp fs canary ret r s.mem)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (frame : Span live sp 2632)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (storage : Eval.Payload.Appended p live s.mem array capacity [(ptr, bytes), (address, others)])
    (room : 3 ≤ capacity) (empty : readLE s.mem (array + 48) 8 = 0)
    (path : CheckedTrace p s t) (entry : t.pc = base + 750) (thread : t.fsBase = fs)
    (leave : Leaving sp array (array + 72) ok t.regs)
    (route : Routed s.mem t.mem sp (r 9) code)
    (runtime : StackReleases p live response base sp array capacity
      [(ptr, bytes), (address, others)] t) :
    ThroughStack p live response base sp array capacity [(ptr, bytes), (address, others)] s
      (Decided r live s.mem sp fs ret code ok) := by
  subst fs
  obtain ⟨cap, data, null⟩ := route.beforeNull slot keep frame limit storage room empty
  obtain ⟨back, deleted, before, out, trace, stop, step, link, tls, restored, result, same⟩ :=
    finishPairNull (env.routed path route slot) entry leave cap data room
      (frame.field 1864 104 (by decide)) null runtime
  refine ⟨t, back, path, entry, deleted, before, out, trace, stop, step, link, tls,
    restored, result, ?_, ?_⟩
  · intro nz
    rw [same _ _ (keep nz) ((slot nz).2.flip.storeField 1864 104 (by decide))]
    exact route.status slot nz
  intro a j span outside
  exact (same a j span (outside.1.storeField 1864 104 (by decide))).trans
    (route.preserved a j outside)

end BtcLean.Impl.ISA.X86.Verify
