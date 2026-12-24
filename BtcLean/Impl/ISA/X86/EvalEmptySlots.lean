import BtcLean.Impl.ISA.X86.EvalEmptyPush
import BtcLean.Impl.ISA.X86.EvalInitialPublished
import BtcLean.Impl.ISA.X86.EvalNullPushed

/-!
  # Growing the represented x86-64 stack by a null slot

  A zero-length push appends 24 null bytes to the header array. All
  nonempty payloads and the reader's buffer keep their own allocations.

  Checked claims:
  * The successful empty read supplies every input of the growth helper.
  * The position update sees the old items followed by an empty item.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove)
open StackItems (Items withItems withRegion Contents Backed)
open Sequence

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {base bias sp low fs canary stack old array buf err ret data stop cursor : Word}
  {op : UInt8} {program : List UInt8} {cap k : Nat} {items : Items}
  {s t : State} {response : State → Option State}

/-- An empty read has returned to a full stack. The live set of the
stored items includes whatever buffer the reader already owned. -/
structure NullRead (p : Permissions) (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (base low sp fs err ret stop array buf : Word) (cap : Nat) (cursor : Word)
    (op : UInt8) (items : Items) (t : State) : Prop where
  /-- Execution resumes at the successful reader dispatch. -/
  pc : t.pc = base + 533
  /-- The thread base is unchanged. -/
  tls : t.fsBase = fs
  /-- The caller's stack and script registers are live. -/
  regs : Live sp (r 6) t.regs
  /-- All fixed caller fields and code survive the read. -/
  frame : Frame p live r m low sp fs err ret stop t.mem
  /-- The main stack is full. -/
  head : Output.Header t.mem (r 7) array (spareSlot array items.length)
    (spareSlot array items.length)
  /-- Every earlier item is represented in the array. -/
  stored : Entries p (withBuffer live buf cap) t.mem array items.length items
  /-- The temporary vector has zero length. -/
  reader : Output.Holds t.mem (sp + 288#64) buf (buf + word cap) []
  /-- The cursor has consumed the full token. -/
  iter : readLE t.mem (sp + 184#64) 8 = cursor
  /-- The interpreter is still evaluating this active branch. -/
  active : (readLE t.mem (sp + 112#64) 4).truncate 32 = -1
  /-- The reader reports success through RAX. -/
  yes : t.regs 0 = 1
  /-- The opcode field holds the token's original encoding. -/
  opcode : readLE t.mem (sp + 180#64) 4 = word op.toNat

/-- Relocating the full array doubles its capacity, preserves each
vector and appends a null header without an allocation for its data. -/
theorem growNullEntries
    (result : FullStack (withItems live items) sp low stack old array buf 0 items.length cap
      m out [])
    (contents : Contents m old items)
    (owned : Backed live (GetOp.UserPermit p.readable) (GetOp.UserPermit p.writable) items)
    (frame : Span live (low + 16) 120) (object : Span live stack 24)
    (slots : DataAllocation (beforeMove (withItems live items) old items.length)
      p array (48 * items.length)) :
    Entries p live out array (2 * items.length) (items ++ [(0, [])]) := by
  have space : DataAllocation (withItems live items) p array (48 * items.length) :=
    StackItems.restrictFresh slots (fun _ h => .inl h)
  have prior := owned.framed frame object result.effects
  have same : StackItems.buffers (items ++ [(0, [])]) = StackItems.buffers items := by
    simp [StackItems.buffers]
  refine ⟨contents.append result.earlier prior result.item, ⟨?_, same.symm ▸ owned.owned⟩, ?_⟩
  · intro a mem
    rcases List.mem_append.mp mem with early | added
    · exact owned.null a early
    simpa using added
  rw [← Nat.mul_assoc, ← StackItems.withItems_buffers, same, StackItems.withItems_buffers]
  exact space

/-- The retained frame and the represented stack supply all inputs of
the growth helper, including its release target. -/
theorem NullRead.inputs
    (h : NullRead p live r m (bias + coreAMD64EvalScriptBase) low sp fs err ret stop
      array buf cap cursor op items s)
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary data k)
    (depth : 0 < items.length ∧ items.length ≤ 1000) :
    NullInputs p (inserting live buf cap items) s.mem bias sp low fs canary (r 7) array buf
      items.length cap := by
  have next : Inputs p (inserting live buf cap items) s.mem r
      (bias + coreAMD64EvalScriptBase) sp low fs err canary data k :=
    env.extend fun _ h => .inl (.inl h)
  have hdr := h.frame
  refine ⟨hdr.mapped prog.ready.text prog.ready.exec env.reserved.image, prog.ready.exec,
    next.reserved.image, next.copy, ?_, ⟨prog.access, prog.write, next.reserved.frame,
      next.reserved.away⟩, hdr.stack, hdr.refs.2.2, hdr.minimal, ⟨hdr.alt, hdr.endAlt⟩,
    h.head, h.stored.2.2, depth, h.reader⟩
  rw [show bias + coreAMD64SizedDeleteBase =
      GetOp.deletePC (bias + coreAMD64EvalScriptBase + 0xd3b0) by
    simp only [GetOp.deletePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  exact next.release

/-- An empty push on a full stack below the depth limit reaches the
position update with its null item in the last occupied slot. -/
theorem NullRead.grow
    (h : NullRead p live r m (bias + coreAMD64EvalScriptBase) low sp fs err ret stop
      old buf cap cursor op items s)
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary data k)
    (push : op.toNat ≤ 78) (depth : 0 < items.length ∧ items.length < 1000)
    (runtime : NullService p (inserting live buf cap items) response bias low old
      items.length s) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ array t, NullVia p (inserting live buf cap items) response bias sp low fs (r 7)
        old array items.length s t ∧
      NullPushed p live r m base low sp fs err ret stop array buf cap cursor items t := by
  obtain ⟨pc, rs, flags, heap, seg⟩ := s
  have loc := h.pc
  have thread := h.tls
  dsimp only at loc thread env
  subst pc seg
  have layout := h.inputs prog env ⟨depth.1, depth.2.le⟩
  obtain ⟨array, t, calls, slots, site, tls, rsp, rbp, script, result⟩ :=
    nullPush layout h.regs.1 h.regs.2.1 h.yes h.frame.version h.active h.opcode push depth.2
      runtime
  have added := growNullEntries result h.stored.1 h.stored.2.1
    (env.copy.frame.mono fun _ h => .inl h) (env.copy.output.1.mono fun _ h => .inl h) slots
  have keep : Updated live low sp (r 7) heap t.mem :=
    fun _ _ span gap _ away => result.effects _ _ (span.mono fun _ h => .inl (.inl h)) gap away
  have same := keep.slot env
  have key := env.copy.key
  refine ⟨array, t, calls, site, tls, ⟨rsp, rbp, script.trans h.regs.2.2⟩, ?_, result.head,
    added, result.reader, (same _ _ (by decide) (by decide)).trans h.iter⟩
  have external (a : Word) (j : Nat) (region : Numeric.Outside live low (r 7) a j)
      (safe : DisjointRead sp 1848 a j) :=
    keep _ _ region.1 (region.2.1.storeField 16 120 (by decide))
      (safe.storeField 112 8 (by decide)) region.2.2
  exact h.frame.after (fun _ _ fits gap _ _ => same _ _ fits (by omega))
    (external _ _ ⟨key.1, key.2.2.2⟩ prog.caller.2.1) external (keep.mapped env prog.write)

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
