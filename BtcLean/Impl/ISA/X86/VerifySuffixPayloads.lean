import BtcLean.Impl.ISA.X86.VerifySuffixArray

/-!
  # Releasing the nonempty prefix in push order

  Keep the intermediate state immediately after the last payload
  release. The verifier reuses its ordinary destructor and the
  concrete service at each iteration, including the final array call.

  Checked claims:
  * The loop reaches the last release with the correct capacity.
  * The payload requests and the array request together form the
    complete checked stack destructor.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Full

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Core.StackItems (Items withItems withRegion prior regionSpan restrictFresh)
open Tokenizer (word)
open SpendImages (coreAMD64VerifyScriptBase)
open KeyHash (flagRegisters)
open VerifyWitness (sp)
open StackCopy (DataAllocation)
open RV64 (Span)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array ptr slot : Word} {capacity : Nat} {s t pre call back : State}
  {m : Memory} {items : Items} {bytes : List UInt8}

/-- The linked payload deletes end at the state before the array call. -/
def Payloads (array : Word) (capacity : Nat) : Items → State → State → Prop
  | [], s, pre => s = pre
  | (ptr, bytes) :: rest, s, pre =>
    ∃ t, ViaDelete permissions (withItems (withRegion live array (24 * capacity)) rest)
      respond coreAMD64VerifyScriptBase sp 798 ptr (word bytes.length) s t ∧
      Payloads array capacity rest t pre

/-- The payload loop followed by the array release is a checked destruction
of the allocated stack with exactly the original list of occupied items. -/
theorem Payloads.checked (path : Payloads array capacity items s pre)
    (done : LastArray flags array capacity pre call back) :
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array capacity
      items s back := by
  induction items generalizing s with
  | nil =>
    rw [Payloads] at path
    rw [path, StackDeleted]
    exact ⟨call, done.request, done.reply, done.abi⟩
  | cons item rest ih =>
    obtain ⟨p, data⟩ := item
    rw [Payloads] at path
    obtain ⟨next, drop, tail⟩ := path
    rw [StackDeleted]
    exact ⟨next, drop, ih tail⟩

private def Released (flags : Script.Flags) (array : Word) (capacity : Nat)
    (items : Items) (s : State) : Prop :=
  ∃ pre call back, Payloads array capacity items s pre ∧
    LastArray flags array capacity pre call back ∧ Retained live sp s.mem pre.mem

private theorem Released.prepend (h : Released flags array capacity items t)
    (drop : ViaDelete permissions (withItems (withRegion live array (24 * capacity)) items)
      respond coreAMD64VerifyScriptBase sp 798 ptr (word bytes.length) s t)
    (keep : Retained live sp s.mem t.mem) :
    Released flags array capacity ((ptr, bytes) :: items) s := by
  obtain ⟨pre, call, back, tail, last, same⟩ := h
  exact ⟨pre, call, back, by rw [Payloads]; exact ⟨t, drop, tail⟩, last,
    fun a n span gap => (same a n span gap).trans (keep a n span gap)⟩

private theorem dropPayloads
    (h : Pending permissions (withRegion live array (24 * capacity)) sp s.mem
      slot ((ptr, bytes) :: items))
    (env : Cleanup permissions live coreAMD64VerifyScriptBase sp s.fsBase
      0xc0ffee 0x5000 (flagRegisters flags) s.mem)
    (thread : s.fsBase = 0x6000)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (slots : DataAllocation live permissions array (24 * capacity))
    (path : CheckedArrives permissions s (SelectedPayload coreAMD64VerifyScriptBase sp
      s.fsBase array (stackEnd slot ((ptr, bytes) :: items)) slot ptr false s.mem)) :
    Released flags array capacity ((ptr, bytes) :: items) s := by
  induction items generalizing slot ptr bytes s with
  | nil =>
    obtain ⟨t, drop, pc, tls, leave, cur, next, kept, _⟩ :=
      h.release env path (stackReleases (array := array) (count := capacity) _ s)
    have cap := (kept.slot env.frame 2000#64 (by decide) (by decide)).trans limit
    have stop : Leaving sp array (slot + 24) false t.regs := by
      simpa [stackEnd, word] using leave
    obtain ⟨call, back, last⟩ := lastArray next (tls.trans thread) pc stop cur cap slots
    exact ⟨t, call, back, by rw [Payloads]; exact ⟨t, drop, by rw [Payloads]⟩, last, kept⟩
  | cons item rest ih =>
    obtain ⟨address, data⟩ := item
    obtain ⟨t, drop, pc, tls, leave, cur, next, kept, suffix, _⟩ :=
      h.release env path (stackReleases (array := array) (count := capacity) _ s)
    have cap := (kept.slot env.frame 2000#64 (by decide) (by decide)).trans limit
    exact (ih suffix next (tls.trans thread) cap (suffix.advance next pc leave cur)).prepend
      drop kept

/-- The concrete stack loop releases all nonempty pushes and reaches
the final array request with the caller's live reads outside spills intact. -/
theorem releasePayloads
    (env : Cleanup permissions live coreAMD64VerifyScriptBase sp s.fsBase
      0xc0ffee 0x5000 (flagRegisters flags) s.mem)
    (thread : s.fsBase = 0x6000) (pc : s.pc = coreAMD64VerifyScriptBase + 750)
    (state : Leaving sp array (stackEnd array items) false s.regs)
    (main : MainStack permissions live s.mem sp array capacity items) :
    ∃ pre call back, Payloads array capacity items s pre ∧
      LastArray flags array capacity pre call back ∧ Retained live sp s.mem pre.mem := by
  obtain ⟨nonempty, fits, header, data, owned, slots⟩ := main
  have limit := header.2.2
  rw [BitVec.add_assoc] at limit
  have spills : Span live (sp + 1864#64) 104 := held (by decide)
  have fit := slots.2.2.2.1
  have bound : 0 + 24 * items.length ≤ 24 * capacity := by omega
  have away := (slots.apart (prior items spills)).flip
  have read : UserSpan permissions.readable array (24 * capacity) := slots.1.2.1
  have pending : Pending permissions (withRegion live array (24 * capacity)) sp s.mem
      array items := ⟨owned.extended slots, data, by omega, by simpa using read.field 0 _ bound,
        by simpa using (regionSpan live fit.le).field 0 _ bound,
        by simpa using away.field 0 _ bound,
        fun _ _ member => ((owned.fresh member).apart spills).flip⟩
  have block : DataAllocation live permissions array (24 * capacity) :=
    restrictFresh slots fun _ hx => .inl hx
  obtain _ | ⟨⟨ptr, bytes⟩, rest⟩ := items
  · exact (nonempty rfl).elim
  exact dropPayloads pending env thread limit block (pending.first env pc state)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Full
