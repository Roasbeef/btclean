import BtcLean.Impl.ISA.X86.EvalCopyCall

/-!
  # The x86-64 interpreter's first copy insertion

  The helper and its return link use 120 bytes immediately below
  the interpreter. This fits inside the 136 bytes reserved for the
  numeric path. The source is the reader's empty data vector.

  Checked claims:
  * Checked execution preserves the helper images and a retained guard.
  * The helper receives the concrete caller link, stack and source.
  * One allocation gives a singleton stack, preserves live reads
    and restores the script pointer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open Numeric (pushLink pushLink_read ViaNew Preserved LiveExit handler)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {r : Nat → Word} {f : Flags}
  {m : Memory} {base sp low stack fs canary err a : Word} {k : Nat}
  {s t : State} {response : State → Option State}

/-- The copy helper borrows the upper 120 bytes below the interpreter.
The interpreter supplies the source, link and null insertion position. -/
structure Resources (p : Permissions) (live : Word → Prop) (m : Memory)
    (base sp low stack fs canary : Word) : Prop where
  /-- The caller stack pointer lies above the reserved area. -/
  depth : sp = low + 136
  /-- The helper can read its frame and return word. -/
  read : UserSpan p.readable (low + 16) 120
  /-- The helper and its caller can write this region. -/
  write : UserSpan p.writable (low + 16) 120
  /-- The nested allocation call has the SysV alignment. -/
  aligned : (low + 16).toNat % 16 = 8
  /-- The allocator preserves the frame and incoming link. -/
  frame : Span live (low + 16) 120
  /-- The linked helper is loaded outside the private frame. -/
  code : Heap.Image live (low + 16) 112 m (base + -0x677e6) coreAMD64StackCopy
  /-- The allocator entry is loaded outside the private frame. -/
  alloc : Heap.Image live (low + 16) 112 m (base + -0x677e6 + 0x33d460) coreAMD64OperatorNew
  /-- The linked copy helper is executable. -/
  exec : UserSpan p.executable (base + -0x677e6) coreAMD64StackCopy.size
  /-- The allocator entry is executable. -/
  entry : UserSpan p.executable (base + -0x677e6 + 0x33d460) coreAMD64OperatorNew.size
  /-- The guard lies outside the helper space and the destination. -/
  key : Span live (fs + 40) 8 ∧ UserSpan p.readable (fs + 40) 8 ∧
    readLE m (fs + 40) 8 = canary ∧ DisjointRead low 136 (fs + 40) 8 ∧
    DisjointRead stack 24 (fs + 40) 8
  /-- The stack object is live, accessible and outside the helper space. -/
  output : Span live stack 24 ∧ UserSpan p.readable stack 24 ∧ UserSpan p.writable stack 24 ∧
    DisjointRead low 136 stack 24

/-- A checked prefix preserving the thread guard retains every input
needed by the copy helper apart from the actual vector contents. -/
theorem Resources.after (h : Resources p live s.mem base sp low stack fs canary)
    (run : CheckedTrace p s t)
    (key : readLE t.mem (fs + 40) 8 = readLE s.mem (fs + 40) 8) :
    Resources p live t.mem base sp low stack fs canary :=
  { h with
    code := ⟨h.code.span, h.code.apart, preserve run h.code.mapped h.exec⟩
    alloc := ⟨h.alloc.span, h.alloc.apart, preserve run h.alloc.mapped h.entry⟩
    key := ⟨h.key.1, h.key.2.1, key.trans h.key.2.2.1, h.key.2.2.2⟩ }

private theorem gap (depth : sp = low + 136) :
    DisjointRead low 136 (sp + 288#64) 24 := by
  rw [depth, BitVec.add_assoc]
  intro i hi
  rw [BitVec.add_assoc, BitVec.add_comm low, BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  change 136 ≤ (424 + i % 2 ^ 64) % 2 ^ 64
  omega

/-- The incoming link and vector references supply the stack copy helper's ABI. -/
theorem layout {image : Word} (h : Resources p live m base sp low stack fs canary)
    (reserved : LiveExit live image sp stack err)
    (access : UserSpan p.readable sp 1848) (ex : UserSpan p.executable base handler.size)
    (top : r 4 = low + 128#64) (dst : r 7 = stack) (pos : r 6 = 0) (src : r 2 = sp + 288#64) :
    StackCopy.Inputs p live (pushLink m low (base + 1017)) r
      (base + -0x677e6) (low + 16) fs canary := by
  have write := h.write.field 112 8 (by decide)
  rw [BitVec.add_assoc] at write
  change UserSpan p.writable (low + 128#64) 8 at write
  obtain ⟨key, tls, value, away, sep⟩ := h.key
  obtain ⟨main, rd, wr, distinct⟩ := h.output
  refine ⟨⟨h.code.span, h.code.apart, mapStore h.code.mapped h.exec write⟩,
    ⟨h.alloc.span, h.alloc.apart, mapStore h.alloc.mapped h.entry write⟩,
    h.exec, h.entry, ?_, h.aligned, h.frame, h.read, ?_, ?_, ?_, ?_, pos, ?_⟩
  · rw [top, BitVec.add_assoc]
    rfl
  · simpa using h.write.field 0 112 (by decide)
  · rw [top, pushLink, Scan.read_eight]
    exact (ex.2 1017 (by decide +kernel)).1
  · rw [dst, pushLink_read away]
    exact ⟨key, tls, value, away.storeField 16 112 (by decide), sep⟩
  · rw [dst, src]
    exact ⟨main, rd, wr, (distinct.storeField 16 120 (by decide)).flip,
      reserved.away.field 288 24 (by decide)⟩
  · rw [src]
    exact ⟨reserved.frame.field 288 24 (by decide), Spend.xSlot access (by decide),
      ((gap h.depth).storeField 16 120 (by decide)).flip⟩

/-- Exactly one 24-byte allocation separates the checked instruction traces. -/
abbrev Via (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base low fresh : Word) (s t : State) : Prop :=
  ViaNew p live response (base + -0x677e6 + 0x33d460)
    (base + -0x677e6 + 540) (low + 16) 24 fresh s t

private theorem canonical {a : Word} {n : Nat} {permit : Word → Prop}
    (span : UserSpan permit a n) (pos : 0 < n) : a.toNat < 2 ^ 47 := by
  simpa using (span.2 0 pos).1

private theorem insertReturn {image : Word} {rs : Nat → Word} {flags : Flags}
    (ex : UserSpan p.executable base handler.size)
    (h : Resources p live m base sp low stack fs canary)
    (reserved : LiveExit live image sp stack err)
    (access : UserSpan p.readable sp 1848)
    (empty : Output.Header m stack 0 0 0)
    (item : Output.Header m (sp + 288#64) 0 0 0)
    (runtime : StackCopy.Runtime p live response (base + -0x677e6) (low + 16)
      ⟨base + 627, r, f, m, fs⟩)
    (run : CheckedTrace p ⟨base + 627, r, f, m, fs⟩
      ⟨base + -0x677e6, rs, flags, pushLink m low (base + 1017), fs⟩)
    (cur : rs 4 = low + 128#64) (saved : rs 5 = sp + 1840)
    (header : rs 3 = stack) (dst : rs 7 = stack) (pos : rs 6 = 0)
    (source : rs 2 = sp + 288#64) :
    ∃ t fresh, Via p live response base low fresh ⟨base + 627, r, f, m, fs⟩ t ∧
      t.pc = base + 1017 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧
      t.regs 3 = stack ∧ t.regs 12 = rs 12 ∧ StackMove.Allocation live p fresh ∧
      Output.Header t.mem fresh 0 0 0 ∧ Output.Header t.mem stack fresh (fresh + 24) (fresh + 24) ∧
      Preserved live low sp stack m t.mem := by
  have env := layout h reserved access ex cur dst pos source
  have nulls : Output.Header (pushLink m low (base + 1017)) (rs 7) 0 0 0 := by
    rw [dst]
    exact empty.after fun i hi => pushLink_read (h.output.2.2.2.field i 8 hi) m
  have data : Output.Header (pushLink m low (base + 1017)) (rs 2) 0 0 0 := by
    rw [source]
    exact item.after fun i hi => pushLink_read ((gap h.depth).field i 8 hi) m
  obtain ⟨call, back, steps, location, code, valid, rsp, link, size, reply, resume,
      before, t, after, _, step, addr, seg, regs, alloc, _, vec, full, keep⟩ :=
    StackCopy.returns_first (f := flags) env nulls data
      (fun s path => runtime s (run.trans path))
  rw [dst] at full keep
  refine ⟨t, back.regs 0, ⟨call, back, run.trans steps, location, code, valid, rsp, link,
    size, reply, resume, rfl, after.tail step⟩, ?_, seg, ?_, regs.2.2.1.trans saved,
    regs.2.1.trans header, regs.2.2.2.1, alloc, vec, full, ?_⟩
  · rw [addr, cur, pushLink, Scan.read_eight]
  · rw [regs.1, cur, h.depth, BitVec.add_assoc]
    rfl
  · intro a j region away
    exact (keep a j region.1 (region.2.1.storeField 16 112 (by decide)) away).trans
      (pushLink_read region.2.1 m)

/-- The interpreter calls the copy helper with the empty reader vector.
The checked return reloads the original stack pointer, frame pointer
and stack object. The new element has three null pointers. -/
theorem insert {image : Word} (mapped : Mapped base handler m)
    (ex : UserSpan p.executable base handler.size)
    (h : Resources p live m base sp low stack fs canary)
    (reserved : LiveExit live image sp stack err)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848)
    (minimal : (readLE m (sp + 68#64) 4).truncate 32 = 0)
    (ptr : readLE m (sp + 160#64) 8 = stack)
    (src : readLE m (sp + 136#64) 8 = sp + 288#64)
    (empty : Output.Header m stack 0 0 0)
    (item : Output.Header m (sp + 288#64) 0 0 0)
    (runtime : StackCopy.Runtime p live response (base + -0x677e6) (low + 16)
      ⟨base + 627, r, f, m, fs⟩) :
    ∃ t fresh, Via p live response base low fresh ⟨base + 627, r, f, m, fs⟩ t ∧
      t.pc = base + 1017 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧
      t.regs 3 = stack ∧ StackMove.Allocation live p fresh ∧
      Output.Header t.mem fresh 0 0 0 ∧ Output.Header t.mem stack fresh (fresh + 24) (fresh + 24) ∧
      Preserved live low sp stack m t.mem := by
  have write : UserSpan p.writable (sp - 8) 8 := by
    rw [h.depth, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have w := h.write.field 112 8 (by decide)
    rw [BitVec.add_assoc] at w
    exact w
  have target : (base + -0x677e6).toNat < 2 ^ 47 := by
    exact canonical h.exec (by decide +kernel)
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, run, dest, tls, cur, saved, header, dst, pos,
      source, stored⟩ :=
    callCopy (f := f) (fs := fs) mapped top bp h.depth access write minimal ptr src
      h.output.2.1 empty target ex
  dsimp only at dest tls cur saved header dst pos source stored
  subst pc thread mem
  obtain ⟨t, fresh, via, addr, seg, rsp, bp, saved, _, alloc, vec, head, keep⟩ :=
    insertReturn ex h reserved access empty item runtime run cur saved header dst pos source
  exact ⟨t, fresh, via, addr, seg, rsp, bp, saved, alloc, vec, head, keep⟩

/-- The first empty-stack insertion leaves the script pointer
in R12 and returns a singleton stack through one allocation. -/
theorem insertWithScript {image : Word} (mapped : Mapped base handler m)
    (ex : UserSpan p.executable base handler.size)
    (h : Resources p live m base sp low stack fs canary)
    (reserved : LiveExit live image sp stack err)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848)
    (minimal : (readLE m (sp + 68#64) 4).truncate 32 = 0)
    (ptr : readLE m (sp + 160#64) 8 = stack)
    (src : readLE m (sp + 136#64) 8 = sp + 288#64)
    (empty : Output.Header m stack 0 0 0)
    (item : Output.Header m (sp + 288#64) 0 0 0)
    (runtime : StackCopy.Runtime p live response (base + -0x677e6) (low + 16)
      ⟨base + 627, r, f, m, fs⟩) :
    ∃ t fresh, Via p live response base low fresh ⟨base + 627, r, f, m, fs⟩ t ∧
      t.pc = base + 1017 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧
      t.regs 3 = stack ∧ t.regs 12 = r 12 ∧ StackMove.Allocation live p fresh ∧
      Output.Header t.mem fresh 0 0 0 ∧ Output.Header t.mem stack fresh (fresh + 24) (fresh + 24) ∧
      Preserved live low sp stack m t.mem := by
  have write : UserSpan p.writable (sp - 8) 8 := by
    rw [h.depth, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have w := h.write.field 112 8 (by decide)
    rw [BitVec.add_assoc] at w
    exact w
  have target : (base + -0x677e6).toNat < 2 ^ 47 := by
    exact canonical h.exec (by decide +kernel)
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, run, dest, tls, cur, saved, header, dst, pos,
      source, script, stored⟩ :=
    callCopyWithScript (f := f) (fs := fs) mapped top bp h.depth access write minimal ptr src
      h.output.2.1 empty target ex
  dsimp only at dest tls cur saved header dst pos source script stored
  subst pc thread mem
  obtain ⟨t, fresh, via, addr, seg, rsp, bp, saved, obj, alloc, vec, head, keep⟩ :=
    insertReturn ex h reserved access empty item runtime run cur saved header dst pos source
  exact ⟨t, fresh, via, addr, seg, rsp, bp, saved, obj.trans script, alloc, vec, head, keep⟩

end BtcLean.Impl.ISA.X86.Eval.Copy
