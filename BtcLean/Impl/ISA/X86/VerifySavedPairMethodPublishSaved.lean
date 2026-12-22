import BtcLean.Impl.ISA.X86.VerifySavedPublish

/-!
  # The main choice with an owned two-element backup

  Unlike the main stack, the saved copy has two occupied slots
  and no spare capacity.

  Checked claims:
  * The witness decision prepares the same saved pair for destruction.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {s t : State} {f : Flags}
  {base sp fs err dst first last : Word}
variable {src : Word} {ok enabled : Bool}

/-- The choice writes its status before the saved destructor
reloads its cursor and 48-byte allocation size. -/
theorem publishSavedPair (text : TemplateText p m sp base verdictCode)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (status : Status p sp err)
    (items : Core.Output.Header m (sp + 2016#64) dst (dst + 48) (dst + 48))
    (chosen : Chosen base sp fs err src (src + 24) (cleared m sp enabled) ok s) :
    CheckedArrives p s (fun t =>
      t.pc = base + 645 ∧ t.fsBase = fs ∧ Leaving sp src (src + 24) ok t.regs ∧
      t.regs 14 = dst ∧ readLE t.mem (sp + 1928#64) 8 = dst + 48 ∧
      readLE t.mem (sp + 1952#64) 8 = 48 ∧ Routed m t.mem sp err (finalCode ok)) := by
  obtain ⟨heap, frame, decision⟩ := chosen
  obtain ⟨first, last, cap⟩ := items
  rw [BitVec.add_assoc] at last cap
  have now := (text.after (cleared_frame m sp enabled)).after frame.whole
  obtain ⟨valid, t, path, pc, tls, leave, start, slots⟩ :=
    publishStack now.1 access write status
      ((frame.slots _ (by decide) (by decide)).trans first)
      ((frame.slots _ (by decide) (by decide)).trans last)
      ((frame.slots _ (by decide) (by decide)).trans cap)
      ((frame.slot _ _ (by decide) (by decide)).trans (cleared_fields m sp enabled).1)
      decision now.2.1
  have fields := releaseSlots_fields (report heap err (finalCode ok)) sp dst (dst + 48) (dst + 48)
  have size : dst + 48 - dst = 48 := by rw [BitVec.add_comm dst, BitVec.add_sub_cancel]
  refine ⟨valid, t, path, pc, tls, leave, start, ?_⟩
  rw [slots]
  exact ⟨fields.1, fields.2.trans size, frame.routedBy (releaseSlots_frame _ _ _ _ _)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
