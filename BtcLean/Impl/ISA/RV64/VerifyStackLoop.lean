import BtcLean.Impl.ISA.RV64.VerifyStackDelete

/-!
  # The RV64 stack destructor loop

  At each increment the saved end cursor still points one past
  the occupied slots. At that cursor the verifier releases the
  whole array, including any spare capacity.

  Checked claims:
  * Every nonempty sequence of owned payloads is released in order.
  * The linked return restores the caller's registers and preserves
    its memory and the verdict chosen before cleanup.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

/-- Words in the outer stack object needed for the final delete. -/
def ArrayBounds (m : Memory) (sp array : Word) (capacity : Nat) : Prop :=
  readLE m (sp + 56) 8 = array ∧ readLE m (sp + 72) 8 = array + word (24 * capacity)

/-- A release that keeps the caller's frame leaves the outer stack's
start and capacity fields intact. -/
theorem ArrayBounds.after {m out : Memory} (h : ArrayBounds m sp array capacity)
    (frame : Span live sp 720) (keep : Tokenizer.Keeps live m out) :
    ArrayBounds out sp array capacity := by
  have fields := stackKept (lo := 0) keep frame
  exact ⟨(fields 56 (by decide) (by decide)).trans h.1,
    (fields 72 (by decide) (by decide)).trans h.2⟩

/-- Starting at the selected payload, the destructor visits each
remaining slot, deletes the array at full capacity and returns to
the saved caller with the original verdict and live bytes. -/
theorem Pending.finish (h : Pending p (withRegion live array (24 * capacity)) s.mem
      slot ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp guard canary r s.mem)
    (bounds : ArrayBounds s.mem sp array capacity)
    (slots : Heap.Fresh live p.readable p.writable 0 0 array (24 * capacity))
    (path : CheckedArrives p s (SelectedPayload base sp guard verdict slot
      (stackEnd slot ((ptr, bytes) :: rest)) ptr r s.mem))
    (runtime : StackReleases p live response base sp array capacity ((ptr, bytes) :: rest) s) :
    ∃ back, StackDeleted p live response base sp array capacity ((ptr, bytes) :: rest) s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  induction rest generalizing slot ptr bytes s with
  | nil =>
    obtain ⟨t, drop, pc, leave, cur, stop, kept, _, release⟩ := h.release env path runtime
    have fields := bounds.after env.frame.2 kept
    rw [StackReleases] at release
    have done : t.regs 9 = slot + 24 := by simpa [stackEnd, word] using stop
    obtain ⟨back, last, before, out, trace, ret, step, link, restore, result, same⟩ :=
      returnArray (env.after kept) pc leave fields.1 fields.2 cur done slots.1.1
        (release slots.1.2.2)
    refine ⟨back, ?_, before, out, trace, ret, step, link, restore, result,
      fun a ha => (same a ha).trans (kept a ha)⟩
    rw [StackDeleted]
    exact ⟨t, drop, by rw [StackDeleted]; exact last⟩
  | cons item rest ih =>
    obtain ⟨next, data⟩ := item
    obtain ⟨t, drop, pc, leave, cur, stop, kept, suffix, release⟩ := h.release env path runtime
    have after := env.after kept
    have selected := suffix.advance after pc leave cur stop
    obtain ⟨back, tail, before, out, trace, ret, step, link, restore, result, same⟩ :=
      ih suffix after (bounds.after env.frame.2 kept) selected release
    refine ⟨back, ?_, before, out, trace, ret, step, link, restore, result,
      fun a ha => (same a ha).trans (kept a ha)⟩
    rw [StackDeleted]
    exact ⟨t, drop, tail⟩

end BtcLean.Impl.ISA.RV64.Verify
