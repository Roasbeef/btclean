import BtcLean.Impl.ISA.X86.VerifySavedCleanup

/-!
  # Publishing the x86-64 verdict before destroying a saved number

  Both status branches reload the saved vector. The temporary
  witness program is empty, so the verifier proceeds directly
  to the saved stack destructor.

  Checked claims:
  * On reaching offset 645 the verifier has the saved allocation
    address, end pointer and exact allocation size.
  * The original stack's capacity and both allocations survive
    the status store and template scratch writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {s : State} {ok enabled : Bool}
  {base sp fs err buf src dst ptr : Word} {n : Nat}

/-- The saved vector has one 24-byte element. Its allocation size
and end occupy the two slots reloaded by the linked destructor. -/
theorem publishSavedNumber (text : TemplateText p m sp base verdictCode)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (status : Status p sp err) (items : SavedNumber sp buf src dst ptr n m)
    (chosen : Chosen base sp fs err src (src + 24) (cleared m sp enabled) ok s) :
    CheckedArrives p s (fun t =>
      t.pc = base + 645 ∧ t.fsBase = fs ∧ Leaving sp src (src + 24) ok t.regs ∧
      t.regs 14 = dst ∧ readLE t.mem (sp + 1928#64) 8 = dst + 24 ∧
      readLE t.mem (sp + 1952#64) 8 = 24 ∧ Routed m t.mem sp err (finalCode ok)) := by
  obtain ⟨heap, frame, decision⟩ := chosen
  obtain ⟨first, last, cap⟩ := items.2.1
  rw [BitVec.add_assoc] at last cap
  have now := (text.after (cleared_frame m sp enabled)).after frame.whole
  obtain ⟨valid, t, path, pc, tls, leave, start, slots⟩ :=
    publishStack now.1 access write status
      ((frame.slots _ (by decide) (by decide)).trans first)
      ((frame.slots _ (by decide) (by decide)).trans last)
      ((frame.slots _ (by decide) (by decide)).trans cap)
      ((frame.slot _ _ (by decide) (by decide)).trans (cleared_fields m sp enabled).1)
      decision now.2.1
  have fields := releaseSlots_fields (report heap err (finalCode ok)) sp dst (dst + 24) (dst + 24)
  have size : dst + 24 - dst = 24 := by rw [BitVec.add_comm dst, BitVec.add_sub_cancel]
  refine ⟨valid, t, path, pc, tls, leave, start, ?_⟩
  rw [slots]
  exact ⟨fields.1, fields.2.trans size, frame.routedBy (releaseSlots_frame _ _ _ _ _)⟩

/-- The saved stack header remains readable outside the verifier
writes, so the payload pointer and its one-byte capacity are intact. -/
theorem Routed.savedItem {heap : Memory} {code : Word}
    (route : Routed m heap sp err code)
    (away : Outside sp err dst 24) (items : SavedNumber sp buf src dst ptr n m) :
    readLE heap dst 8 = ptr ∧ readLE heap (dst + 16) 8 = ptr + 1 := by
  have same : readLE heap dst 8 = readLE m dst 8 := by
    simpa using route.preserved _ _ (away.field 0 8 (by decide))
  have original := items.2.2.2.1
  exact ⟨same.trans original.1,
    (route.preserved _ _ (away.field 16 8 (by decide))).trans original.2.2⟩

end BtcLean.Impl.ISA.X86.Verify
