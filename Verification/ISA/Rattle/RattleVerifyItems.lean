import RattleVerifyDelete
import BtcLean.Impl.ISA.X86.VerifyStackFinish
import BtcLean.Impl.ISA.X86.VerifyStackView
import BtcLean.Impl.ISA.X86.VerifySequencePoolReader

/-!
  # The main destructor with nonempty payloads

  Either the two original operands or a single true result
  can remain live at the start of cleanup. Preserve the state
  returned by the last call in either case.

  Checked claims:
  * The destructor releases each pending payload in order.
  * The array service returns to the guarded block with the same verdict.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp)
open Core.StackItems (withRegion withItems Items prior regionSpan restrictFresh)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {ok : Bool} {array slot ptr : Word}
  {m : Memory} {items : Items} {s t : State} {bytes : List UInt8}

/-- A checked payload release precedes the tail of the same list of
releases and preserves the input frame outside the caller spill area. -/
theorem LastStack.prepend (h : LastStack flags ok array items t)
    (drop : ViaDelete permissions (withItems (withRegion live array 96) items)
      respond coreAMD64VerifyScriptBase sp 798 ptr (word bytes.length) s t)
    (keep : Verify.Retained live sp s.mem t.mem) :
    LastStack flags ok array ((ptr, bytes) :: items) s := by
  obtain ⟨back, deleted, ready, same⟩ := h
  refine ⟨back, ?_, ready, fun a n span gap => (same a n span gap).trans (keep a n span gap)⟩
  rw [StackDeleted]
  exact ⟨t, drop, deleted⟩

/-- The four-slot allocation owns the pending payloads and lies
outside the spill area used by the verified destructor. -/
theorem array_pending (fits : items.length ≤ 4)
    (storage : Eval.Payload.Appended permissions live m array 4 items) :
    Pending permissions (withRegion live array 96) sp m array items ∧
      DataAllocation live permissions array 96 := by
  obtain ⟨data, owned, slots⟩ := storage
  have spills : Span live (sp + 1864#64) 104 := held (by decide)
  have fit := slots.2.2.2.1
  have bound : 0 + 24 * items.length ≤ 24 * 4 := by omega
  have away := (slots.apart (prior items spills)).flip
  have read : UserSpan permissions.readable array (24 * 4) := slots.1.2.1
  refine ⟨⟨owned.extended slots, data, by omega, ?_, ?_, ?_,
    fun _ _ member => ((owned.fresh member).apart spills).flip⟩, ?_⟩
  · simpa using read.field 0 _ bound
  · simpa using (regionSpan live fit.le).field 0 _ bound
  · simpa using away.field 0 _ bound
  exact restrictFresh slots fun _ hx => .inl hx

private theorem drop_payloads
    (h : Pending permissions (withRegion live array 96) sp s.mem slot ((ptr, bytes) :: items))
    (env : Cleanup permissions live coreAMD64VerifyScriptBase sp s.fsBase
      0xc0ffee 0x5000 (flagRegisters flags) s.mem)
    (thread : s.fsBase = 0x6000)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + 96#64)
    (slots : DataAllocation live permissions array 96)
    (path : CheckedArrives permissions s (SelectedPayload coreAMD64VerifyScriptBase sp
      s.fsBase array (stackEnd slot ((ptr, bytes) :: items)) slot ptr ok s.mem)) :
    LastStack flags ok array ((ptr, bytes) :: items) s := by
  induction items generalizing slot ptr bytes s with
  | nil =>
    obtain ⟨t, drop, pc, tls, leave, cur, next, kept, _⟩ :=
      h.release env path (stackReleases (array := array) (count := 4) _ s)
    have cap := (kept.slot env.frame 2000#64 (by decide) (by decide)).trans limit
    have stop : Leaving sp array (slot + 24) ok t.regs := by
      simpa [stackEnd, word] using leave
    exact (last_array next (tls.trans thread) pc stop cur cap slots).prepend drop kept
  | cons item rest ih =>
    obtain ⟨address, data⟩ := item
    obtain ⟨t, drop, pc, tls, leave, cur, next, kept, suffix, _⟩ :=
      h.release env path (stackReleases (array := array) (count := 4) _ s)
    have cap := (kept.slot env.frame 2000#64 (by decide) (by decide)).trans limit
    have tail := ih suffix next (tls.trans thread) cap (suffix.advance next pc leave cur)
    exact tail.prepend drop kept

/-- Deleting a nonempty stack with no null headers releases every
payload in order and resumes after the final array service. -/
theorem last_items (frame : ReleaseFrame flags array (stackEnd array items) ok s)
    (pc : s.pc = coreAMD64VerifyScriptBase + 750)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + 96#64)
    (nonempty : items ≠ []) (fits : items.length ≤ 4)
    (storage : Eval.Payload.Appended permissions live s.mem array 4 items) :
    LastStack flags ok array items s := by
  obtain ⟨pending, slots⟩ := array_pending fits storage
  have env := frame.env
  rw [← frame.tls] at env
  obtain _ | ⟨⟨ptr, bytes⟩, rest⟩ := items
  · exact (nonempty rfl).elim
  exact drop_payloads pending env frame.tls limit slots (pending.first env pc frame.bounds)

#assert_axioms LastStack.prepend
#assert_axioms array_pending
#assert_axioms last_items

end BtcLean.Impl.ISA.X86.Rattle
