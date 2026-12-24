import BtcLean.Impl.ISA.X86.VerifyZeroKeyFirst
import BtcLean.Impl.ISA.X86.VerifyBackupAgainNull

/-!
  # Both backup iterations with an empty key

  The second source slot has equal null pointers. It fills the second
  saved header without an allocation and ends the copy loop.

  Checked claims:
  * The second iteration changes only its own header and reaches +1637.
  * The path has one header allocation and at most one payload allocation.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh emptyTop)
open Eval.Payload.Initial (zeroKeyItems)
open GetOp (UserPermit)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

/-- The saved empty key ends the loop at the publication block. -/
structure KeySaved (b u : State) : Prop where
  /-- No service runs during the second iteration. -/
  path : CheckedTrace permissions b u
  /-- The final cursor comparison selects publication. -/
  pc : u.pc = coreAMD64VerifyScriptBase + 1637
  /-- The caller registers and thread remain live. -/
  caller : u.fsBase = 0x6000 ∧ Live sp (registers 9) u.regs
  /-- The whole saved array is still selected. -/
  array : u.regs 14 = vector
  /-- The second saved header contains three zeros. -/
  item : Output.Header u.mem (cursor true) 0 0 0
  /-- Only the second saved header has changed. -/
  writes : Framed b.mem u.mem (cursor true) 24

/-- The null key header bypasses the allocator from the repeated
loop entry and reaches the final cursor comparison. -/
theorem saveKey (h : FirstSlot signature t b)
    (src : Output.Header b.mem (source true) 0 0 0)
    (stop : readLE b.mem (sp + 1904#64) 8 = Core.SequencePool.headers 2 + 48)
    (loaded : Mapped coreAMD64VerifyScriptBase verdictCode b.mem)
    (ex : UserSpan permissions.executable coreAMD64VerifyScriptBase verdictCode.size) :
    ∃ u, KeySaved b u := by
  have index : b.regs 3 = source true := h.slots.1
  have base : b.regs 13 = cursor true := h.slots.2.1
  obtain ⟨seg, sp', bp, err⟩ := h.caller
  have phase := backupAgainNull (r := b.regs) (f := b.flags) (fs := b.fsBase) loaded
    (by rw [index]; exact sourceRead true) (by rw [base]; exact cursorWrite true)
    (by rw [index]; exact src.1) (by rw [index]; exact src.2.1) ex
  rw [← h.pc] at phase
  obtain ⟨_, c, path, pc, tls, top, frame, status, old, dst, vec, len, arg, mem⟩ := phase
  have first : CheckedTrace permissions b c := path
  rw [base] at mem dst
  rw [index] at old
  have clear : Framed b.mem c.mem (cursor true) 24 := by
    rw [mem]
    unfold StackCopy.cleared
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  have input := VectorFrame.header clear
    (separate (by decide) (by decide) (by decide)) src
  have stage := backupNullSetup (fs := c.fsBase) (f := c.flags) (Eval.preserve first loaded ex)
    len dst arg (by rw [old]; exact sourceRead true) (cursorWrite true)
    (by rw [old]; exact separate (by decide) (by decide) (by decide))
    (by rw [old]; exact input.1) (by rw [old]; exact input.2.1) ex
  rw [← pc] at stage
  obtain ⟨_, v, trace, loc, thread, heap, rsp, rbp, err', addr, dest, start, null, zero⟩ := stage
  have next : CheckedTrace permissions c v := trace
  have keep : Framed b.mem v.mem (cursor true) 24 := by
    rw [heap]
    exact fun a k gap => (backupHeader_frame _ _ _ _ a k gap).trans (clear a k gap)
  have header : Output.Header v.mem (cursor true) 0 0 0 := by
    rw [heap]
    exact backupHeader_fields ..
  have finish := (keep _ _ (separate (by decide) (by decide) (by decide))).trans stop
  have final := backupAdvance (fs := v.fsBase) (f := v.flags)
    (Eval.preserve (first.trans next) loaded ex)
    (readable (by decide)) (rbp.trans (frame.trans bp)) dest
    (Spend.xSlot (cursorWrite true) (by decide))
    (separate (by decide) (by decide) (by decide)) finish ex
  rw [← loc] at final
  obtain ⟨_, u, advance, site, seg', out, stack, link, orig, head, slot, array⟩ := final
  rw [null, zero] at out
  rw [addr, old] at site
  refine ⟨u, (first.trans next).trans advance, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [site]
    decide
  · exact seg'.trans (thread.trans (tls.trans seg))
  · exact stack.trans (rsp.trans (top.trans sp'))
  · exact link.trans (rbp.trans (frame.trans bp))
  · exact orig.trans (err'.trans (status.trans err))
  · exact array.trans (start.trans (vec.trans h.slots.2.2))
  · rw [out]
    exact header.setFinish _
  rw [out]
  exact Framed.write (by decide) keep

/-- The complete loop has one array request, the selected signature
iteration and the empty-key iteration. -/
def ZeroKeyBoth (signature : List UInt8) (t u : State) : Prop :=
  ∃ s b v, SavedPairRequest t s ∧ Granted 1302 vector 48 s b ∧
    SignatureSaved signature b v ∧ KeySaved v u

/-- Clearing the second header leaves the first iteration's results. -/
theorem KeySaved.kept (h : KeySaved b u) : Kept true b.mem u.mem :=
  fun a n _ _ other => h.writes a n other

/-- An enabled P2SH branch copies both items after its first request. -/
theorem bothZeroKey (h : ZeroKeyStack flags signature (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (size : signature.length ≤ 520)
    (request : SavedPairRequest t s) : ∃ u, ZeroKeyBoth signature t u := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨_, ⟨image, ex, _⟩, span⟩ := Split.caller (sig := sig) small
  have start : Mapped coreAMD64VerifyScriptBase verdictCode t.mem := h.frame.2 image ex span
  have grant := headers request
  obtain ⟨v, left⟩ := saveSignature h small size request grant
  have first := left.slot
  have keep := first.kept.prior
  have spills : Heap.Preserved (occupied vector) sp 1920 t.mem v.mem :=
    (Heap.of_framed request.writes).trans fun _ _ span gap =>
      keep _ _ span (gap.storeField 1864 8 (by decide))
  have loaded : Mapped coreAMD64VerifyScriptBase verdictCode s.mem :=
    Eval.preserve request.path start ex
  have code := keep.mapped (initial (held (by decide +kernel)))
    (separate (by decide) (by decide +kernel) (by decide)) loaded
  have stop := (keep _ _ (initial (held (by decide)))
    (separate (by decide) (by decide) (by decide))).trans request.bounds.1
  obtain ⟨u, right⟩ := saveKey first (emptyKey (zeroKeyStack h spills)) stop code ex
  exact ⟨u, s, _, v, request, grant, left, right⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
