import BtcLean.Impl.ISA.X86.StackMoveData
import BtcLean.Impl.ISA.X86.GetOpRuntime
import BtcLean.Impl.ISA.X86.GetOp
import BtcLean.Impl.ISA.X86.EvalLoop

/-!
  # The first x86-64 vector move

  The empty stack needs one 24-byte allocation. With a successful
  response the linked continuation transfers the source header into
  the new allocation and checks the caller's thread canary.

  Checked claims:
  * The first insertion makes exactly one allocation request and
    returns with the callee saves and caller stack restored.
  * The source is cleared and the stack owns its former vector.
  * Payload bytes live outside the headers and frame retain their values.
-/

namespace BtcLean.Impl.ISA.X86.StackMove

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base sp fs buf last limit canary ret : Word}
  {live : Word → Prop} {response : State → Option State}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The guard matches the TLS word. The linked return restores the
callee-saved registers and pops the caller's link. -/
theorem cleanup (mapped : Mapped base coreAMD64StackMove m)
    (stack : r 4 = sp + 96) (cur : regs 4 = sp + 8)
    (saved : Saved m sp canary r) (access : UserSpan p.readable sp 104)
    (tls : UserSpan p.readable (fs + 40) 8) (value : readLE m (fs + 40) 8 = canary)
    (slot : readLE m (sp + 96#64) 8 = ret) (valid : ret.toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64StackMove.size) :
    Returns p ⟨base + 90, regs, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.mem = m) := by
  obtain ⟨s15, s14, s13, s12, s5, s3, key⟩ := saved
  change RunToRet (some p) _ _
  have exec : Need (some p) (fun p => UserSpan p.executable base coreAMD64StackMove.size) :=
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

/-- The private area includes the nested call's link, 40 local bytes
and six saved registers. The caller's return word follows it. -/
structure Inputs (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base sp fs canary : Word) : Prop where
  /-- The pinned insertion helper remains available after the external call. -/
  code : Heap.Image live sp 96 m base coreAMD64StackMove
  /-- The call targets the mapped allocator at the same load bias. -/
  alloc : Heap.Image live sp 96 m (base + 0x2d7bf0) coreAMD64OperatorNew
  /-- Instruction fetches are permitted in the insertion helper. -/
  exec : UserSpan p.executable base coreAMD64StackMove.size
  /-- The mapped allocator entry is executable. -/
  entry : UserSpan p.executable (base + 0x2d7bf0) coreAMD64OperatorNew.size
  /-- The caller places the return word at the incoming RSP. -/
  stack : r 4 = sp + 96
  /-- The nested call enters with the SysV alignment. -/
  aligned : sp.toNat % 16 = 8
  /-- The runtime preserves the private frame and the incoming return word. -/
  frame : Span live sp 104
  /-- Loads may read both the private frame and the caller link. -/
  read : UserSpan p.readable sp 104
  /-- The private frame admits register saves, spills and the call. -/
  write : UserSpan p.writable sp 96
  /-- The return PC is a canonical user address. -/
  link : (readLE m (r 4) 8).toNat < 2 ^ 47
  /-- The TLS canary lies outside all three writable regions. -/
  key : Span live (fs + 40) 8 ∧ UserSpan p.readable (fs + 40) 8 ∧
    readLE m (fs + 40) 8 = canary ∧ DisjointRead sp 96 (fs + 40) 8 ∧
    DisjointRead (r 7) 24 (fs + 40) 8 ∧ DisjointRead (r 6) 24 (fs + 40) 8
  /-- The stack and source headers are distinct live objects outside the private frame. -/
  output : Span live (r 7) 24 ∧ UserSpan p.readable (r 7) 24 ∧ UserSpan p.writable (r 7) 24 ∧
    DisjointRead (r 7) 24 sp 104 ∧ DisjointRead (r 7) 24 (r 6) 24
  /-- The helper can read and clear the source header. -/
  source : Span live (r 6) 24 ∧ UserSpan p.readable (r 6) 24 ∧ UserSpan p.writable (r 6) 24 ∧
    DisjointRead (r 6) 24 sp 104

/-- Successful allocation provides space for exactly one three-word header. -/
def Allocation (live : Word → Prop) (p : Permissions) (ptr : Word) : Prop :=
  Heap.Fresh live (fun x => x.toNat < 2 ^ 47 ∧ p.readable x)
    (fun x => x.toNat < 2 ^ 47 ∧ p.writable x) 0 0 ptr 24

/-- On the linked allocation call, the runtime returns a fresh header
and preserves live bytes, the ABI registers and FS base. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (entry : State) : Prop :=
  ∀ s, CheckedTrace p entry s → s.pc = base + 0x2d7bf0 →
    Mapped s.pc coreAMD64OperatorNew s.mem → UserSpan p.executable s.pc coreAMD64OperatorNew.size →
    s.regs 4 = sp → sp.toNat % 16 = 8 → readLE s.mem sp 8 = base + 400 → s.regs 7 = 24 →
    ∃ t, response s = some t ∧ GetOp.Resumes live s t ∧ Allocation live p (t.regs 0)

/-- The source is empty and the stack holds its previous vector. Live
reads outside the private frame and two headers remain unchanged. -/
def Returned (live : Word → Prop) (p : Permissions) (r : Nat → Word) (sp fs : Word)
    (m : Memory) (buf finish limit fresh : Word) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ Allocation live p fresh ∧
  Output.Header t.mem (r 6) 0 0 0 ∧ Output.Header t.mem fresh buf finish limit ∧
  Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
  ∀ a j, Span live a j → DisjointRead sp 96 a j → DisjointRead (r 7) 24 a j →
    DisjointRead (r 6) 24 a j → readLE t.mem a j = readLE m a j

private theorem Saved.after (saved : Saved m sp canary r)
    (frame : Span live sp 104) (output : DisjointRead (r 7) 24 sp 104)
    (src : DisjointRead (r 6) 24 sp 104)
    (keep : ∀ a j, Span live a j → DisjointRead (r 7) 24 a j → DisjointRead (r 6) 24 a j →
      readLE out a j = readLE m a j) :
    Saved out sp canary r := by
  have same (off : Word) (fits : off.toNat + 8 ≤ 104) :
      readLE out (sp + off) 8 = readLE m (sp + off) 8 := by
    apply keep
    · simpa using frame.field off.toNat 8 fits
    · simpa using output.field off.toNat 8 fits
    · simpa using src.field off.toNat 8 fits
  simp (disch := decide) only [Saved, same]
  exact saved

private theorem link_apart (sp : Word) : DisjointRead sp 96 (sp + 96#64) 8 := by
  have h : DisjointRead (sp + 0#64) 96 (sp + 96#64) 8 :=
    DisjointRead.atOffsets sp (by decide)
  simpa using h

private theorem finish (env : Inputs p live m r base sp fs canary)
    (frame : Framed m heap sp 96) (saved : Saved heap sp canary r)
    (keep : Tokenizer.Keeps live heap out) (offset : readLE heap (sp + 16#64) 8 = 0)
    (pending : Pending r regs) (stack : regs 4 = sp + 8)
    (fresh : Allocation live p (regs 0)) (item : Output.Header m (r 6) buf last limit) :
    Returns p ⟨base + 400, regs, f, out, fs⟩
      (Returned live p r sp fs m buf last limit (regs 0)) := by
  have mapped := keep.mapped env.code.span (frame.mapped env.code.apart env.code.mapped)
  obtain ⟨header, vec, output, sep, distinct⟩ := env.output
  obtain ⟨payload, source, clear, away⟩ := env.source
  obtain ⟨key, tls, val, gap, outKey, srcKey⟩ := env.key
  have access : UserSpan p.readable sp 96 := by simpa using env.read.field 0 96 (by decide)
  have zero := (keep.read (env.frame.field 16 8 (by decide))).trans offset
  have src : Output.Header out (r 6) buf last limit := by
    apply (VectorFrame.header frame (Output.narrow away.flip (by decide)) item).after
    exact fun i hi => keep.read (payload.field i 8 hi)
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, run, dest, segment, cur, installed⟩ :=
    insert (f := f) (fs := fs) mapped stack pending zero rfl access vec output source clear
      fresh.2.1 src env.exec
  dsimp only at dest segment cur installed
  subst pc thread
  have preserve : ∀ a j, Span live a j → DisjointRead (r 7) 24 a j →
      DisjointRead (r 6) 24 a j → readLE mem a j = readLE heap a j := by
    intro a j range outside beyond
    rw [installed, result_read outside beyond (Heap.Fresh.apart fresh range), keep.read range]
  have caller (a : Word) (j : Nat) (range : Span live a j) (safe : DisjointRead sp 96 a j)
      (o : DisjointRead (r 7) 24 a j) (s : DisjointRead (r 6) 24 a j) :
      readLE mem a j = readLE m a j :=
    (preserve a j range o s).trans (frame a j safe)
  have finalGuard := (caller _ _ key gap outKey srcKey).trans val
  have slot : readLE mem (sp + 96#64) 8 = readLE m (r 4) 8 := by
    rw [env.stack]
    exact caller _ _ (env.frame.field 96 8 (by decide)) (link_apart sp)
      (sep.field 96 8 (by decide)) (away.field 96 8 (by decide))
  apply Returns.prepend run
  obtain ⟨before, after, path, ret, step, link, fsEq, restored, same⟩ :=
    cleanup (f := flags) (Eval.preserve run mapped env.exec) env.stack cur
      (saved.after env.frame sep away preserve) env.read tls finalGuard slot env.link env.exec
  obtain ⟨empty, moved, full⟩ :=
    headers distinct (fresh.1.apart header) (fresh.1.apart payload) out buf last limit
  refine ⟨before, after, path, ret, step, link, fsEq, restored, fresh, ?_⟩
  rw [same]
  exact ⟨installed.symm ▸ empty, installed.symm ▸ moved, installed.symm ▸ full, caller⟩

private theorem canonical {a : Word} {n : Nat} {permit : Word → Prop}
    (span : UserSpan permit a n) (pos : 0 < n) : a.toNat < 2 ^ 47 := by
  simpa using (span.2 0 pos).1

/-- On a null stack the linked move helper makes a single 24-byte
request, then returns with the source vector transferred into the
first element and all other live reads outside the frame preserved. -/
theorem returns_first (env : Inputs p live m r base sp fs canary)
    (empty : Output.Header m (r 7) 0 0 0)
    (item : Output.Header m (r 6) buf last limit)
    (runtime : Runtime p live response base sp ⟨base, r, f, m, fs⟩) :
    ∃ s t, CheckedTrace p ⟨base, r, f, m, fs⟩ s ∧
      s.pc = base + 0x2d7bf0 ∧ Mapped s.pc coreAMD64OperatorNew s.mem ∧
      UserSpan p.executable s.pc coreAMD64OperatorNew.size ∧ s.regs 4 = sp ∧
      readLE s.mem sp 8 = base + 400 ∧ s.regs 7 = 24 ∧
      response s = some t ∧ GetOp.Resumes live s t ∧
      Returns p t (Returned live p r sp fs m buf last limit (t.regs 0)) := by
  obtain ⟨_, valid, value, guardSafe, _⟩ := env.key
  obtain ⟨_, vec, _, sep, _⟩ := env.output
  have outside : DisjointRead sp 96 (r 7) 24 := Output.narrow sep.flip (by decide)
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, entry, dest, segment, init, frame, saved⟩ :=
    start (f := f) env.code.mapped env.code.apart env.write env.stack vec outside empty valid
      guardSafe value env.exec
  dsimp only at dest segment init frame saved
  subst pc thread
  have target := canonical env.entry (by decide +kernel)
  obtain ⟨_, s, call, site, tls, stack, size, link, across, offset, scratch, localSaves⟩ :=
    request (f := flags) (fs := fs) (Eval.preserve entry env.code.mapped env.exec)
      env.code.apart env.write init saved vec (VectorFrame.header frame outside empty)
      target env.exec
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
  have pending : Pending r t.regs := by
    simp (disch := decide) only [Pending, held]
    exact across
  have outer : Framed m s.mem sp 96 := fun a j h => (scratch a j h).trans (frame a j h)
  obtain ⟨addr, regs, flags', out, segment⟩ := t
  dsimp only at back top thread keep pending fresh ⊢
  subst addr segment
  exact finish env outer localSaves keep offset pending top fresh item

/-- If the source contains live bytes disjoint from the frame and both
caller headers, the first element contains those same bytes on return. -/
theorem Returned.holds {fresh : Word} {data : List UInt8} {t : State}
    (h : Returned live p r sp fs m buf (buf + Tokenizer.word data.length) limit fresh t)
    (src : Output.Holds m (r 6) buf limit data)
    (payload : Span live buf data.length)
    (frame : DisjointRead sp 96 buf data.length)
    (stack : DisjointRead (r 7) 24 buf data.length)
    (input : DisjointRead (r 6) 24 buf data.length) :
    Output.Holds t.mem fresh buf limit data := by
  obtain ⟨_, _, _, _, _, moved, _, keep⟩ := h
  refine ⟨moved, ?_⟩
  intro i hi
  have same := keep _ _ (payload.field i 1 (by omega)) (frame.field i 1 (by omega))
    (stack.field i 1 (by omega)) (input.field i 1 (by omega))
  rw [BtcLean.Impl.Btcd.RiscV.readByte, BtcLean.Impl.Btcd.RiscV.readByte] at same
  apply Eq.trans _ (src.2 i hi)
  simpa [Tokenizer.word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

end BtcLean.Impl.ISA.X86.StackMove
