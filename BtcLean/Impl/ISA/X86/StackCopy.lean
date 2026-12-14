import BtcLean.Impl.ISA.X86.StackCopyData
import BtcLean.Impl.ISA.X86.StackMove

/-!
  # The first x86-64 stack allocation and empty vector copy

  The empty stack needs one 24-byte allocation. With a successful
  response the linked continuation copies the empty item into the
  new allocation and checks the caller's thread canary.

  Checked claims:
  * The first request uses 24 bytes regardless of the source length.
  * The first empty insertion makes exactly one allocation request and
    returns with the callee saves and caller stack restored.
  * Both source and destination have three null pointers.
  * Live bytes outside the stack header and frame retain their values.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open StackMove (Allocation)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base sp fs canary ret : Word}
  {live : Word → Prop} {response : State → Option State}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The guard matches the TLS word. The linked return restores the
callee-saved registers and pops the caller's link. -/
theorem cleanup (mapped : Mapped base coreAMD64StackCopy m)
    (stack : r 4 = sp + 112) (cur : regs 4 = sp + 8)
    (saved : Saved m sp canary r) (access : UserSpan p.readable sp 120)
    (tls : UserSpan p.readable (fs + 40) 8) (value : readLE m (fs + 40) 8 = canary)
    (slot : readLE m (sp + 112#64) 8 = ret) (valid : ret.toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    Returns p ⟨base + 458, regs, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.mem = m) := by
  obtain ⟨s15, s14, s13, s12, s5, s3, key⟩ := saved
  change RunToRet (some p) _ _
  have exec : Need (some p) (fun p => UserSpan p.executable base coreAMD64StackCopy.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [cur, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), tls, ?_⟩
  rw [key, value, ite_eq_right (by simp)]
  x86_block mapped
  simp only [cur, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 7 refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [slot]
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte, stack,
    BitVec.add_assoc, BitVec.reduceAdd, s3, s5, s12, s13, s14, s15, and_true]
  exact valid

/-- The private area includes the nested call's link, 56 local bytes
and six saved registers. The caller's return word follows it. -/
structure Inputs (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base sp fs canary : Word) : Prop where
  /-- The pinned insertion helper remains available after the external call. -/
  code : Heap.Image live sp 112 m base coreAMD64StackCopy
  /-- The call targets the mapped allocator at the same load bias. -/
  alloc : Heap.Image live sp 112 m (base + 0x33d460) coreAMD64OperatorNew
  /-- Instruction fetches are permitted in the insertion helper. -/
  exec : UserSpan p.executable base coreAMD64StackCopy.size
  /-- The mapped allocator entry is executable. -/
  entry : UserSpan p.executable (base + 0x33d460) coreAMD64OperatorNew.size
  /-- The caller places the return word at the incoming RSP. -/
  stack : r 4 = sp + 112
  /-- The nested call enters with the SysV alignment. -/
  aligned : sp.toNat % 16 = 8
  /-- The runtime preserves the private frame and the incoming return word. -/
  frame : Span live sp 120
  /-- Loads may read both the private frame and the caller link. -/
  read : UserSpan p.readable sp 120
  /-- The private frame admits register saves, spills and the call. -/
  write : UserSpan p.writable sp 112
  /-- The return PC is a canonical user address. -/
  link : (readLE m (r 4) 8).toNat < 2 ^ 47
  /-- The TLS canary lies outside the frame and the stack header. -/
  key : Span live (fs + 40) 8 ∧ UserSpan p.readable (fs + 40) 8 ∧
    readLE m (fs + 40) 8 = canary ∧ DisjointRead sp 112 (fs + 40) 8 ∧
    DisjointRead (r 7) 24 (fs + 40) 8
  /-- The stack and source headers are distinct live objects outside the private frame. -/
  output : Span live (r 7) 24 ∧ UserSpan p.readable (r 7) 24 ∧ UserSpan p.writable (r 7) 24 ∧
    DisjointRead (r 7) 24 sp 120 ∧ DisjointRead (r 7) 24 (r 2) 24
  /-- The insertion position is null on an unallocated stack. -/
  position : r 6 = 0
  /-- The helper can read the caller's source header. -/
  source : Span live (r 2) 24 ∧ UserSpan p.readable (r 2) 24 ∧
    DisjointRead (r 2) 24 sp 120

/-- On the linked allocation call, the runtime returns a fresh header
and preserves live bytes, the ABI registers and FS base. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (entry : State) : Prop :=
  ∀ s, CheckedTrace p entry s → s.pc = base + 0x33d460 →
    Mapped s.pc coreAMD64OperatorNew s.mem → UserSpan p.executable s.pc coreAMD64OperatorNew.size →
    s.regs 4 = sp → sp.toNat % 16 = 8 → readLE s.mem sp 8 = base + 540 → s.regs 7 = 24 →
    ∃ t, response s = some t ∧ GetOp.Resumes live s t ∧ Allocation live p (t.regs 0)

/-- The stack holds one empty item. The source still has its three
null pointers and live reads outside the private frame and stack
header retain their original values. -/
def Returned (live : Word → Prop) (p : Permissions) (r : Nat → Word) (sp fs : Word)
    (m : Memory) (fresh : Word) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ Allocation live p fresh ∧
  Output.Header t.mem (r 2) 0 0 0 ∧ Output.Header t.mem fresh 0 0 0 ∧
  Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
  ∀ a j, Span live a j → DisjointRead sp 112 a j → DisjointRead (r 7) 24 a j →
    readLE t.mem a j = readLE m a j

/-- The guard and callee saves survive updates confined to the output,
the length spill and non-live bytes. -/
theorem Saved.after (saved : Saved m sp canary r)
    (frame : Span live sp 120) (output : DisjointRead (r 7) 24 sp 120)
    (keep : ∀ a j, Span live a j → DisjointRead (r 7) 24 a j →
      DisjointRead (sp + 32#64) 8 a j → readLE out a j = readLE m a j) :
    Saved out sp canary r := by
  have same (off : Word) (lo : 48 ≤ off.toNat) (fits : off.toNat + 8 ≤ 120) :
      readLE out (sp + off) 8 = readLE m (sp + off) 8 := by
    apply keep
    · simpa using frame.field off.toNat 8 fits
    · simpa using output.field off.toNat 8 fits
    · apply DisjointRead.atOffsets
      intro i
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  simp (disch := decide) only [Saved, same]
  exact saved

/-- The helper frame ends at the caller's link word. -/
theorem link_apart (sp : Word) : DisjointRead sp 112 (sp + 112#64) 8 := by
  have h : DisjointRead (sp + 0#64) 112 (sp + 112#64) 8 :=
    DisjointRead.atOffsets sp (by decide)
  simpa using h

private theorem finish (env : Inputs p live m r base sp fs canary)
    (frame : Framed m heap sp 112) (saved : Saved heap sp canary r)
    (keep : Tokenizer.Keeps live heap out)
    (offset : readLE heap (sp + 16#64) 8 = r 2)
    (count : readLE heap (sp + 24#64) 8 = 1)
    (pending : Pending r regs) (stack : regs 4 = sp + 8)
    (fresh : Allocation live p (regs 0)) (item : Output.Header m (r 2) 0 0 0) :
    Returns p ⟨base + 540, regs, f, out, fs⟩
      (Returned live p r sp fs m (regs 0)) := by
  have mapped := keep.mapped env.code.span (frame.mapped env.code.apart env.code.mapped)
  obtain ⟨header, _, output, sep, distinct⟩ := env.output
  obtain ⟨payload, source, away⟩ := env.source
  obtain ⟨key, tls, val, gap, outKey⟩ := env.key
  have access : UserSpan p.readable sp 112 := by simpa using env.read.field 0 112 (by decide)
  have ptr := (keep.read (env.frame.field 16 8 (by decide))).trans offset
  have cap := (keep.read (env.frame.field 24 8 (by decide))).trans count
  have src : Output.Header out (r 2) 0 0 0 := by
    apply (VectorFrame.header frame (Output.narrow away.flip (by decide)) item).after
    exact fun i hi => keep.read (payload.field i 8 hi)
  have free : DisjointRead sp 112 (regs 0) 24 :=
    Output.narrow (fresh.1.apart env.frame) (by decide)
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, run, dest, segment, cur, installed⟩ :=
    insert (f := f) (fs := fs) mapped stack pending ptr cap rfl access env.write output source
      fresh.2.1 src free (Heap.Fresh.apart fresh payload) env.exec
  dsimp only at dest segment cur installed
  subst pc thread
  have preserve : ∀ a j, Span live a j → DisjointRead (r 7) 24 a j →
      DisjointRead (sp + 32#64) 8 a j → readLE mem a j = readLE heap a j := by
    intro a j range outside spill
    rw [installed, result_read outside (Heap.Fresh.apart fresh range) spill, keep.read range]
  have caller (a : Word) (j : Nat) (range : Span live a j) (safe : DisjointRead sp 112 a j)
      (o : DisjointRead (r 7) 24 a j) : readLE mem a j = readLE m a j :=
    (preserve a j range o (safe.storeField 32 8 (by decide))).trans (frame a j safe)
  have finalGuard := (caller _ _ key gap outKey).trans val
  have slot : readLE mem (sp + 112#64) 8 = readLE m (r 4) 8 := by
    rw [env.stack]
    exact caller _ _ (env.frame.field 112 8 (by decide)) (link_apart sp)
      (sep.field 112 8 (by decide))
  apply Returns.prepend run
  obtain ⟨before, after, path, ret, step, link, fsEq, restored, same⟩ :=
    cleanup (f := flags) (Eval.preserve run mapped env.exec) env.stack cur
      (saved.after env.frame sep preserve) env.read tls finalGuard slot env.link env.exec
  obtain ⟨empty, full⟩ := headers (fresh.1.apart header) free out
  have intact : Output.Header mem (r 2) 0 0 0 := by
    apply item.after
    intro i hi
    exact caller _ _ (payload.field i 8 hi)
      ((Output.narrow away.flip (by decide : 112 ≤ 120)).field i 8 hi)
      (distinct.field i 8 hi)
  refine ⟨before, after, path, ret, step, link, fsEq, restored, fresh, ?_⟩
  rw [same]
  exact ⟨intact, installed.symm ▸ empty, installed.symm ▸ full, caller⟩

private theorem canonical {a : Word} {n : Nat} {permit : Word → Prop}
    (span : UserSpan permit a n) (pos : 0 < n) : a.toNat < 2 ^ 47 := by
  simpa using (span.2 0 pos).1

/-- For any source vector the first insertion into a null stack reaches
the same 24-byte allocation, keeping the source address, capacity,
callee saves and thread guard in the helper's private frame. -/
theorem requestHeader (env : Inputs p live m r base sp fs canary)
    (empty : Output.Header m (r 7) 0 0 0) :
    ∃ s, CheckedTrace p ⟨base, r, f, m, fs⟩ s ∧
      s.pc = base + 0x33d460 ∧ Mapped s.pc coreAMD64OperatorNew s.mem ∧
      UserSpan p.executable s.pc coreAMD64OperatorNew.size ∧ s.regs 4 = sp ∧
      readLE s.mem sp 8 = base + 540 ∧ s.regs 7 = 24 ∧ s.fsBase = fs ∧ Pending r s.regs ∧
      readLE s.mem (sp + 16#64) 8 = r 2 ∧ readLE s.mem (sp + 24#64) 8 = 1 ∧
      Framed m s.mem sp 112 ∧ Saved s.mem sp canary r := by
  obtain ⟨_, valid, value, guardSafe, _⟩ := env.key
  obtain ⟨_, vec, _, sep, _⟩ := env.output
  have outside : DisjointRead sp 112 (r 7) 24 := Output.narrow sep.flip (by decide)
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, entry, dest, segment, init, frame, saved, ptr⟩ :=
    start (f := f) env.code.mapped env.code.apart env.write env.stack vec outside empty
      env.position valid
      guardSafe value env.exec
  dsimp only at dest segment init frame saved ptr
  subst pc thread
  have target := canonical env.entry (by decide +kernel)
  obtain ⟨_, s, call, site, tls, stack, size, link, across, offset, count, scratch, localSaves⟩ :=
    request (f := flags) (fs := fs) (Eval.preserve entry env.code.mapped env.exec)
      env.code.apart (by simpa using env.read.field 0 112 (by decide)) env.write init saved ptr
      target env.exec
  have path := entry.trans call
  have image : Mapped s.pc coreAMD64OperatorNew s.mem := by
    rw [site]
    exact Eval.preserve path env.alloc.mapped env.entry
  have executable : UserSpan p.executable s.pc coreAMD64OperatorNew.size := site.symm ▸ env.entry
  exact ⟨s, path, site, image, executable, stack, link, size, tls, across, offset, count,
    fun a j h => (scratch a j h).trans (frame a j h), localSaves⟩

/-- With a null stack and empty source the helper allocates one vector,
copies the empty item and returns with the source and all live reads
outside the frame and stack header intact. -/
theorem returns_first (env : Inputs p live m r base sp fs canary)
    (empty : Output.Header m (r 7) 0 0 0)
    (item : Output.Header m (r 2) 0 0 0)
    (runtime : Runtime p live response base sp ⟨base, r, f, m, fs⟩) :
    ∃ s t, CheckedTrace p ⟨base, r, f, m, fs⟩ s ∧
      s.pc = base + 0x33d460 ∧ Mapped s.pc coreAMD64OperatorNew s.mem ∧
      UserSpan p.executable s.pc coreAMD64OperatorNew.size ∧ s.regs 4 = sp ∧
      readLE s.mem sp 8 = base + 540 ∧ s.regs 7 = 24 ∧
      response s = some t ∧ GetOp.Resumes live s t ∧
      Returns p t (Returned live p r sp fs m (t.regs 0)) := by
  obtain ⟨s, path, site, image, executable, stack, link, size, tls, across, offset, count,
    outer, localSaves⟩ := requestHeader (f := f) env empty
  obtain ⟨t, reply, resume, fresh⟩ :=
    runtime s path site image executable stack env.aligned link size
  refine ⟨s, t, path, site, image, executable, stack, link, size, reply, resume, ?_⟩
  obtain ⟨back, top, thread, held, keep⟩ := resume
  rw [stack, link] at back
  rw [stack] at top
  rw [tls] at thread
  have pending : Pending r t.regs := by
    simp (disch := decide) only [Pending, held]
    exact across
  obtain ⟨addr, regs, flags', out, segment⟩ := t
  dsimp only at back top thread keep pending fresh ⊢
  subst addr segment
  exact finish env outer localSaves keep offset count pending top fresh item

end BtcLean.Impl.ISA.X86.StackCopy
