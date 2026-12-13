import BtcLean.Impl.ISA.X86.NumberPayload
import BtcLean.Impl.ISA.X86.GetOpRuntime
import BtcLean.Impl.ISA.X86.GetOp

/-!
  # The x86-64 serializer return for positive small integers

  The linked allocation call is the only external transition. The
  caller supplies fresh storage and the ABI guarantees at that call.
  The serializer writes the result and restores its caller.

  Checked claims:
  * The canary check and six pops precede a checked RET.
  * The serializer requests one byte for each positive integer through
    16, then returns the vector with the ScriptNum encoding.
  * All live reads outside the result and frame remain unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Number

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base sp fs buf canary ret : Word} {live : Word → Prop} {response : State → Option State}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The guard matches the TLS word. The linked return restores the
callee-saved registers and returns the result vector address in RAX. -/
theorem cleanup (mapped : Mapped base coreAMD64ScriptNum m)
    (stack : r 4 = sp + 128) (ready : Ready sp (r 7) buf regs)
    (saved : Saved m sp canary r) (access : UserSpan p.readable sp 136)
    (tls : UserSpan p.readable (fs + 40) 8) (value : readLE m (fs + 40) 8 = canary)
    (slot : readLE m (sp + 128#64) 8 = ret) (valid : ret.toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64ScriptNum.size) :
    Returns p ⟨base + 58, regs, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = r 7 ∧ t.mem = m) := by
  obtain ⟨cur, ptr, _⟩ := ready
  obtain ⟨s15, s14, s13, s12, s5, s3, key, _⟩ := saved
  change RunToRet (some p) _ _
  have exec : Need (some p) (fun p => UserSpan p.executable base coreAMD64ScriptNum.size) :=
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
    ptr, BitVec.add_assoc, BitVec.reduceAdd, s3, s5, s12, s13, s14, s15, and_true]
  exact valid

/-- The private area includes the nested call's link, 72 local bytes
and six saved registers. The caller's return word follows it. -/
structure Inputs (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base sp fs canary : Word) : Prop where
  /-- The pinned serializer remains available after the external call. -/
  code : Heap.Image live sp 128 m base coreAMD64ScriptNum
  /-- The call targets the mapped allocator at the same load bias. -/
  alloc : Heap.Image live sp 128 m (base + 0x2d63a0) coreAMD64OperatorNew
  /-- Instruction fetches are permitted in the serializer. -/
  exec : UserSpan p.executable base coreAMD64ScriptNum.size
  /-- The mapped allocator entry is executable. -/
  entry : UserSpan p.executable (base + 0x2d63a0) coreAMD64OperatorNew.size
  /-- The caller places the return word at the incoming RSP. -/
  stack : r 4 = sp + 128
  /-- The nested call enters with the SysV alignment. -/
  aligned : sp.toNat % 16 = 8
  /-- The runtime preserves the private frame and the incoming return word. -/
  frame : Span live sp 136
  /-- Loads may read both the private frame and the caller link. -/
  read : UserSpan p.readable sp 136
  /-- The private frame admits register saves, spills and the call. -/
  write : UserSpan p.writable sp 128
  /-- The return PC is a canonical user address. -/
  link : (readLE m (r 4) 8).toNat < 2 ^ 47
  /-- The thread canary is live, readable and separate from both write areas. -/
  key : Span live (fs + 40) 8 ∧ UserSpan p.readable (fs + 40) 8 ∧
    readLE m (fs + 40) 8 = canary ∧ DisjointRead sp 128 (fs + 40) 8 ∧
    DisjointRead (r 7) 24 (fs + 40) 8
  /-- The output header cannot alias a save, the return word or the new buffer. -/
  output : Span live (r 7) 24 ∧ UserSpan p.writable (r 7) 24 ∧ DisjointRead (r 7) 24 sp 136

/-- A successful response supplies a fresh, accessible one-byte buffer. -/
def Allocation (live : Word → Prop) (p : Permissions) (buf : Word) : Prop :=
  Heap.Fresh live (fun x => x.toNat < 2 ^ 47 ∧ p.readable x)
    (fun x => x.toNat < 2 ^ 47 ∧ p.writable x) 0 0 buf 1

/-- The runtime contract applies only on reaching the mapped operator new
with the one-byte request, its aligned stack and exact return address. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (entry : State) : Prop :=
  ∀ s, CheckedTrace p entry s → s.pc = base + 0x2d63a0 →
    Mapped s.pc coreAMD64OperatorNew s.mem → UserSpan p.executable s.pc coreAMD64OperatorNew.size →
    s.regs 4 = sp → sp.toNat % 16 = 8 → readLE s.mem sp 8 = base + 262 → s.regs 7 = 1 →
    ∃ t, response s = some t ∧ GetOp.Resumes live s t ∧ Allocation live p (t.regs 0)

/-- The result vector owns one encoded byte. The caller recovers its stack,
saved registers and all live reads outside the frame and result header. -/
def Returned (live : Word → Prop) (p : Permissions) (r : Nat → Word) (sp fs : Word)
    (m : Memory) (n : Nat) (buf : Word) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = r 7 ∧
  Allocation live p buf ∧ Output.Holds t.mem (r 7) buf (buf + 1) (Script.ScriptNum.encode n) ∧
  ∀ a j, Span live a j → DisjointRead sp 128 a j → DisjointRead (r 7) 24 a j →
    readLE t.mem a j = readLE m a j

private theorem Saved.after (saved : Saved m sp canary r)
    (frame : Span live sp 136) (output : DisjointRead (r 7) 24 sp 136)
    (keep : ∀ a j, Span live a j → DisjointRead (sp + 40#64) 24 a j → DisjointRead (r 7) 24 a j →
      readLE out a j = readLE m a j) :
    Saved out sp canary r := by
  have same (off : Word) (fits : off.toNat + 8 ≤ 136)
      (sep : ∀ i : Fin 8, 24 ≤ (off + BitVec.ofNat 64 i.val - 40#64).toNat) :
      readLE out (sp + off) 8 = readLE m (sp + off) 8 := by
    apply keep
    · simpa using frame.field off.toNat 8 fits
    · exact DisjointRead.atOffsets sp sep
    · simpa using output.field off.toNat 8 fits
  simp (disch := decide) only [Saved, same]
  exact saved

private theorem available (access : UserSpan p.readable sp 136) :
    UserSpan p.readable sp 128 := by
  simpa using access.field 0 128 (by decide)

private theorem link_apart (sp : Word) : DisjointRead sp 128 (sp + 128#64) 8 := by
  have h : DisjointRead (sp + 0#64) 128 (sp + 128#64) 8 :=
    DisjointRead.atOffsets sp (by decide)
  simpa using h

private theorem finish {n : Nat} (lo : 0 < n) (hi : n ≤ 16)
    (num : r 6 = BitVec.ofNat 64 n) (env : Inputs p live m r base sp fs canary)
    (frame : Framed m heap sp 128) (saved : Saved heap sp canary r)
    (keep : Tokenizer.Keeps live heap out) (capacity : readLE heap (sp + 8#64) 8 = 1)
    (pending : Pending (r 7) (r 6) regs) (stack : regs 4 = sp + 8)
    (fresh : Allocation live p (regs 0)) :
    Returns p ⟨base + 262, regs, f, out, fs⟩ (Returned live p r sp fs m n (regs 0)) := by
  have mapped := keep.mapped env.code.span (frame.mapped env.code.apart env.code.mapped)
  obtain ⟨header, output, sep⟩ := env.output
  obtain ⟨key, tls, val, gap, distinct⟩ := env.key
  have localBytes : Span live sp 128 := by simpa using env.frame.field 0 128 (by decide)
  have cap := (keep.read (env.frame.field 8 8 (by decide))).trans capacity
  have arg := (keep.read (env.frame.field 16 8 (by decide))).trans saved.2.2.2.2.2.2.2
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, run, dest, segment, ready, holds, installed⟩ :=
    encoded (f := f) (fs := fs) lo hi num mapped (available env.read) env.write stack pending
      cap arg rfl fresh.2.1 fresh.1.2.1 (Heap.Fresh.apart fresh localBytes)
      (fresh.1.apart header) output env.exec
  dsimp only at dest segment ready holds installed
  subst pc thread
  have preserve : ∀ a j, Span live a j → DisjointRead (sp + 40#64) 24 a j →
      DisjointRead (r 7) 24 a j → readLE mem a j = readLE heap a j := by
    intro a j range outside beyond
    rw [installed, Output.install_frame _ _ _ _ _ _ beyond, scratch_frame _ _ _ _ _ outside,
      (Heap.Fresh.apart fresh range).read_store, keep.read range]
  have caller (a : Word) (j : Nat) (range : Span live a j)
      (safe : DisjointRead sp 128 a j) (beyond : DisjointRead (r 7) 24 a j) :
      readLE mem a j = readLE m a j :=
    (preserve a j range (safe.storeField 40 24 (by decide)) beyond).trans (frame a j safe)
  have finalGuard := (caller _ _ key gap distinct).trans val
  have slot : readLE mem (sp + 128#64) 8 = readLE m (r 4) 8 := by
    rw [env.stack]
    exact caller _ _ (env.frame.field 128 8 (by decide)) (link_apart sp)
      (sep.field 128 8 (by decide))
  apply Returns.prepend run
  obtain ⟨before, after, path, ret, last, link, fsEq, restored, result, same⟩ :=
    cleanup (f := flags) (Eval.preserve run mapped env.exec) env.stack ready
      (saved.after env.frame sep preserve) env.read tls finalGuard slot env.link env.exec
  refine ⟨before, after, path, ret, last, link, fsEq, restored, result, fresh, ?_, ?_⟩
  · rw [same]
    exact holds
  · rw [same]
    exact caller

private theorem canonical {a : Word} {n : Nat} {permit : Word → Prop}
    (span : UserSpan permit a n) (pos : 0 < n) : a.toNat < 2 ^ 47 := by
  simpa using (span.2 0 pos).1

/-- The full linked serializer reaches operator new with size one and
the exact pushed link. Under its successful return contract, the linked
continuation returns the one-byte encoding and restores the caller. -/
theorem returns_small {n : Nat} (lo : 0 < n) (hi : n ≤ 16)
    (num : r 6 = BitVec.ofNat 64 n) (env : Inputs p live m r base sp fs canary)
    (runtime : Runtime p live response base sp ⟨base, r, f, m, fs⟩) :
    ∃ s t, CheckedTrace p ⟨base, r, f, m, fs⟩ s ∧
      s.pc = base + 0x2d63a0 ∧ Mapped s.pc coreAMD64OperatorNew s.mem ∧
      UserSpan p.executable s.pc coreAMD64OperatorNew.size ∧ s.regs 4 = sp ∧
      readLE s.mem sp 8 = base + 262 ∧ s.regs 7 = 1 ∧
      response s = some t ∧ GetOp.Resumes live s t ∧
      Returns p t (Returned live p r sp fs m n (t.regs 0)) := by
  have nz : r 6 ≠ 0 := by
    rw [num]
    interval_cases n <;> decide
  obtain ⟨_, valid, value, guardSafe, _⟩ := env.key
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, entry, dest, segment, init, frame, saved⟩ :=
    start (f := f) env.code.mapped env.code.apart env.write env.stack nz valid guardSafe value
      env.exec
  dsimp only at dest segment init frame saved
  subst pc thread
  have target := canonical env.entry (by decide +kernel)
  obtain ⟨_, s, call, site, tls, stack, size, link, across, capacity, scratch, localSaves⟩ :=
    request (f := flags) (fs := fs) lo hi num (Eval.preserve entry env.code.mapped env.exec)
      env.code.apart (available env.read) env.write env.aligned init saved target env.exec
  have path := entry.trans call
  have image : Mapped s.pc coreAMD64OperatorNew s.mem := by
    rw [site]
    exact Eval.preserve path env.alloc.mapped env.entry
  have executable : UserSpan p.executable s.pc coreAMD64OperatorNew.size := site.symm ▸ env.entry
  obtain ⟨t, reply, resume, fresh⟩ :=
    runtime s path site image executable stack env.aligned link size
  refine ⟨s, t, path, site, image, executable, stack, link, size, reply, resume, ?_⟩
  obtain ⟨back, top, thread, held, keep⟩ := resume
  rw [stack, link] at back
  rw [stack] at top
  rw [tls] at thread
  have pending : Pending (r 7) (r 6) t.regs := by
    simp (disch := decide) only [Pending, held]
    exact across
  have outer : Framed m s.mem sp 128 := fun a j h => (scratch a j h).trans (frame a j h)
  obtain ⟨addr, regs, flags', out, segment⟩ := t
  dsimp only at back top thread keep pending fresh ⊢
  subst addr segment
  exact finish lo hi num env outer localSaves keep capacity pending top fresh

end BtcLean.Impl.ISA.X86.Number
