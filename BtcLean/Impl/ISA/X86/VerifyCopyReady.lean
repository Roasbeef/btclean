import BtcLean.Impl.ISA.X86.VerifyCopyFinish

/-!
  # The x86-64 saved one-item stack at the locking script setup

  The two checked request paths and the two allocator responses
  compose before installing the destination header. The caller can
  observe both vector headers and the copied byte.

  Checked claims:
  * Both vector headers name live, separate one-byte payloads equal
    to the byte in the original source.
  * The verifier reaches offset 408 with its saved P2SH bit,
    status pointer and other protected caller reads intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

/-- Both reached allocations return fresh storage at the checked
links. Each link occupies the same readable stack word. -/
def ViaCopies (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf src dst ptr : Word) (s u : State) : Prop :=
  UserSpan p.readable (sp + 1864) 8 ∧
    ∃ call, ViaCopyVector p live response base sp buf src dst s call ∧
      CopyPending p live base sp buf src dst s call ∧
      ViaNew p (betweenCalls (vectorLive live buf src dst) sp) response
        (base + 0x2cf370) (base + 1342) (sp + 1864) 1 ptr call u ∧
      Number.Allocation (vectorLive live buf src dst) p ptr

/-- The two stacks contain the original byte in different allocations.
The saved P2SH bit and all live caller reads above the spill area
outside the new stack header retain their values. -/
def Copied (live : Word → Prop) (base sp buf src dst ptr : Word) (s u : State) : Prop :=
  u.pc = base + 408 ∧ u.fsBase = s.fsBase ∧ Live sp (s.regs 15) u.regs ∧
    (readLE u.mem (sp + 1896#64) 4).truncate 32 = 1 ∧
    Output.Header u.mem (sp + 1984) src (src + 24) (src + 24) ∧
    Output.Header u.mem (sp + 2016) dst (dst + 24) (dst + 24) ∧
    Output.Header u.mem src buf (buf + 1) (buf + 1) ∧
    Output.Header u.mem dst ptr (ptr + 1) (ptr + 1) ∧
    u.mem buf = s.mem buf ∧ u.mem ptr = s.mem buf ∧
    ∀ a k, Span live a k → DisjointRead sp 1920 a k → DisjointRead (sp + 2016) 24 a k →
      readLE u.mem a k = readLE s.mem a k

variable {p : Permissions} {live : Word → Prop} {base sp buf src dst ptr : Word}
  {s t : State} {response : State → Option State}

private theorem above : DisjointRead sp 1920 (sp + 1984) 24 := by
  simpa only [BitVec.add_zero] using
    DisjointRead.atOffsets sp (dst := 0#64) (src := 1984) (width := 1920) (count := 24) (by decide)

/-- Installing the saved stack changes its own three words and
preserves the original stack, payload and completed copy. -/
theorem publishCopy (env : CopyResources p live base sp buf src)
    (mapped : Mapped base verdictCode s.mem) (input : CopyStart base sp buf src s)
    (vec : StackMove.Allocation (sourceLive live buf src) p dst)
    (alloc : Number.Allocation (vectorLive live buf src dst) p ptr)
    (pc : t.pc = base + 1637) (fs : t.fsBase = s.fsBase) (args : Live sp (s.regs 15) t.regs)
    (reg : t.regs 14 = dst) (fields : CopyFields live sp buf src s.mem t.mem)
    (header : Output.Header t.mem dst ptr (ptr + 1) (ptr + 1)) (copy : t.mem ptr = s.mem buf) :
    CheckedArrives p t (Copied live base sp buf src dst ptr s) := by
  obtain ⟨q, r, f, m, tls⟩ := t
  dsimp only at pc fs args reg fields header copy
  subst q tls
  obtain ⟨_, _, _, _, _, main, item⟩ := input
  obtain ⟨valid, u, path, loc, seg, kept, saved, writes⟩ :=
    installCopy (f := f) (fs := s.fsBase) (fields.mapped env env.body env.ex mapped)
      env.read env.write args reg fields.2.1 env.ex
  have frame : Span (sourceLive live buf src) sp 2632 := sourceSpan env.frame
  have slot : Span (sourceLive live buf src) (sp + 1984) 24 := frame.field 1984 24 (by decide)
  have original := main.after (out := m) fun i hi =>
    fields.2.2.2 _ _ (slot.field i 8 hi) (above.field i 8 hi)
  have update := frame.field 2016 24 (by decide)
  have dest := alloc.apart (update.mono (fun _ x => .inl x))
  have byte := env.byte.apart (env.frame.field 2016 24 (by decide))
  have source := env.item.apart ((env.frame.field 2016 24 (by decide)).mono (fun _ x => .inl x))
  refine ⟨valid, u, path, loc, seg, kept, ?_, ?_, saved,
    VectorFrame.header writes source.flip (fields.source env item),
    VectorFrame.header writes (vec.apart update).flip header, ?_, ?_, ?_⟩
  · rw [writes _ _ (DisjointRead.atOffsets _ (by decide))]
    exact fields.2.2.1
  · exact VectorFrame.header writes (DisjointRead.atOffsets _ (by decide)) original
  · have h := writes.byte byte.flip (i := 0) (by decide)
    simp only [Tokenizer.word, BitVec.add_zero] at h
    exact h.trans (fields.byte env)
  · have h := writes.byte dest.flip (i := 0) (by decide)
    simp only [Tokenizer.word, BitVec.add_zero] at h
    exact h.trans copy
  · intro a k span low high
    exact (writes _ _ high).trans (fields.2.2.2 _ _ (sourceSpan span) low)

/-- For an enabled P2SH copy of one single-byte stack item, the linked
verifier makes the two checked allocation requests, copies that byte
and resumes at the locking script setup with both stacks intact. -/
theorem saveByte (env : CopyResources p live base sp buf src)
    (mapped : Mapped base verdictCode s.mem)
    (alloc : Mapped (base + 0x2cf370) coreAMD64OperatorNew s.mem)
    (input : CopyStart base sp buf src s)
    (runtime : CopyRuntime p live response base sp buf src s) :
    ∃ dst ptr u, ViaCopies p live response base sp buf src dst ptr s u ∧
      Copied live base sp buf src dst ptr s u := by
  obtain ⟨dst, call, vector, pending⟩ := reachCopyPayload env mapped alloc input runtime
  obtain ⟨back, reply, resumed, fresh⟩ := runtime.2 dst call vector pending.1
  have item := input.2.2.2.2.2.2
  obtain ⟨_, t, path, pc, fs, args, reg, fields, header, copy⟩ :=
    finishCopyByte env mapped item vector.2 pending resumed fresh
  obtain ⟨_, u, run, done⟩ :=
    publishCopy env mapped input vector.2 fresh pc fs args reg fields header copy
  obtain ⟨site, code, ex, top, _, slot, link, size⟩ := pending.1
  rw [top] at slot link
  exact ⟨dst, back.regs 0, u, ⟨slot, call, vector, pending,
    ⟨call, back, .refl, site, code, ex, top, link, size, reply, resumed, rfl, path.trans run⟩,
    fresh⟩, done⟩

end BtcLean.Impl.ISA.X86.Verify
