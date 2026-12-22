import BtcLean.Impl.ISA.X86.VerifyNullAdvance

/-!
  # The key source after backing up the null signature

  Only the key owns bytes. Its original read permissions and its
  position in the source array survive the first checked iteration.

  Checked claims:
  * The original array and key survive the header reservation and writes.
  * The second iteration requests the full key length.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {key sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

/-- The incoming caller, active vector, key and the
private counter lie outside the reserved region. -/
theorem nullBefore (h : NullStack flags key m t)
    {dst : Word} (later : vector.toNat ≤ dst.toNat) {x : Word}
    (active : Core.StackItems.withRegion
      (withItems live [(0, []), (Core.SequencePool.payload 1, key)])
        (Core.SequencePool.headers 2) 48 x ∨
      (x - tag).toNat < 8) : occupied dst x := by
  change 0x4580000 ≤ dst.toNat at later
  rcases active with (old | vec) | privateWord
  · have cap := h.earlier x old
    change x.toNat < 0x4000000 + 1024 * 2 at cap
    exact .inl (by omega)
  · have b := Core.SequencePool.region (pointer := Core.SequencePool.headers 2) (n := 48)
      (by decide) vec
    change 0x4200040 ≤ x.toNat ∧ x.toNat < 0x4200040 + 48 at b
    exact .inl (by omega)
  have b := Core.SequencePool.region (pointer := tag) (n := 8) (by decide) privateWord
  exact .inr (le_trans (by decide : 0x4581000 ≤ tag.toNat) b.1)


/-- An iteration only needs the selected payload from the first
interpreter return, with its original access permission. -/
theorem nullPayload {bytes : List UInt8}
    (h : NullStack flags key m t)
    {buf : Word} (pos : 0 < bytes.length)
    (mem : (buf, bytes) ∈ [(0, []), (Core.SequencePool.payload 1, key)]) :
    UserSpan permissions.readable buf bytes.length ∧ Span (occupied vector) buf bytes.length ∧
    DisjointRead (sp + 1864#64) 8 buf bytes.length := by
  have own := h.main.storage.2.1
  have alloc := own.fresh mem pos
  have span := own.owned.span (List.mem_filter.mpr ⟨mem, by
    simpa using List.ne_nil_of_length_pos pos⟩)
  rw [StackItems.withItems_buffers] at span
  exact ⟨alloc.1.2.1, span.mono fun _ x => nullBefore h (by decide) (.inl (.inl x)),
    (alloc.apart (held (by decide))).flip⟩

/-- All three pointer fields and all bytes of each original item
survive writes outside the prior storage or below +1920. -/
theorem nullStack
    (h : NullStack flags key m t)
    (keep : Heap.Preserved (occupied vector) sp 1920 t.mem out) :
    ItemStack permissions live out sp (Core.SequencePool.headers 2) 2
      [(0, []), (Core.SequencePool.payload 1, key)] := by
  have header := h.main.header.after (out := out) fun i hi =>
    keep _ _ ((initial (held (by decide) : Span live (sp + 1984#64) 24)).field i 8 hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead sp 1920 (sp + 1984#64) 24).field i 8 hi)
  obtain ⟨contents, own, alloc⟩ := h.main.storage
  have stack : Span live sp 1920 := held (by decide)
  have array : Span (occupied vector) (Core.SequencePool.headers 2) 48 :=
    (StackItems.regionSpan (withItems live [(0, []), (Core.SequencePool.payload 1, key)])
      (addr := Core.SequencePool.headers 2) (n := 48) (by decide)).mono fun _ x =>
        nullBefore h (by decide) (.inl x)
  refine ⟨h.main.nonempty, h.main.fits, header, contents.after (StackItems.headersOfReads ?_)
    (own.protectedReads ?_), own, alloc⟩
  · intro i k fit
    exact keep _ _ (array.field i k fit) ((h.main.apart stack).field i k fit)
  intro a k region away
  exact keep _ _ (region.mono fun _ x => nullBefore h (by decide) (.inl (.inl x)))
    (away _ _ stack)

/-- The next checked iteration clears the second slot and
passes the exact key length to the linked allocator. -/
theorem secondNull (h : NullAdvanced t b)
    (pos : 0 < key.length) (small : key.length ≤ 520)
    (item : Output.Holds b.mem (source true) address (address + word key.length) key)
    (code : Mapped coreAMD64VerifyScriptBase verdictCode b.mem)
    (ex : UserSpan permissions.executable coreAMD64VerifyScriptBase verdictCode.size)
    (new : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew b.mem)
    (exec : UserSpan permissions.executable coreAMD64OperatorNewBase coreAMD64OperatorNew.size) :
    ∃ c, Pending true key.length b c := by
  have pc : b.pc = coreAMD64VerifyScriptBase + 1428 := h.pc
  have old : b.regs 3 = source true := h.slots.1
  have dst : b.regs 13 = cursor true := h.slots.2.1
  obtain ⟨tls, rsp, rbp, err⟩ := h.caller
  have phase := backupAgain (f := b.flags) (fs := b.fsBase) (buf := address)
    code (readable (by decide)) (writable (by decide) (by decide)) rsp rbp
    (by rw [old]; exact sourceRead true) (by rw [dst]; exact cursorWrite true)
    pos small (by rw [old]; exact item.1.1) (by rw [old]; exact item.1.2.1) (by decide) ex
  rw [← pc] at phase
  obtain ⟨_, c, path, target, thread, stack, frame, status, src, dest, base, len, size,
    link, read, mem⟩ := phase
  have trace : CheckedTrace permissions b c := path
  have entry : c.pc = coreAMD64OperatorNewBase := target
  rw [dst] at mem
  refine ⟨c, trace, ⟨target, ?_, ?_, stack, by rw [stack]; decide, read, link, size⟩,
    ⟨thread.trans tls, frame, status.trans err⟩, ⟨src.trans old, dest.trans dst, base.trans
    h.slots.2.2⟩, len, ?_, mem⟩
  · rw [entry]
    exact Eval.preserve trace new exec
  · rw [entry]
    exact exec
  rw [mem]
  exact copyCleared (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
