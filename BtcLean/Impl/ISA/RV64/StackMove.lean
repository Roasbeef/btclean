import BtcLean.Impl.ISA.RV64.StackMoveData
import BtcLean.Impl.ISA.RV64.GetOpRuntime

/-!
  # Returning the first RV64 stack element

  The caller supplies a stack with no backing storage and a distinct
  source header. The helper requests a single new element and transfers
  the three pointers. The allocator preserves the live bytes and the
  integer calling convention.

  Checked claims:
  * The request reaches the mapped operator new with size 24.
  * The source is empty on return and the first stack element holds
    its old pointers.
  * The caller regains its registers and all disjoint live bytes.
-/

namespace BtcLean.Impl.ISA.RV64.StackMove

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {r regs : Nat → Word} {m heap out : Memory} {base sp guard canary buf : Word}

/-- The caller supplies the mapped functions, stack space, initialized guard
and a separate vector header. The live set identifies bytes that operator
new must preserve, including the stack helper frame. -/
structure Inputs (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base sp guard canary : Word) : Prop where
  /-- The stack helper is mapped outside the private frame. -/
  code : Heap.Image live sp 112 m base coreRV64StackMove
  /-- The checked call destination contains the pinned operator new. -/
  alloc : Heap.Image live sp 112 m (base + 0x210bc0) coreRV64OperatorNew
  /-- Fetches are permitted throughout the stack helper. -/
  exec : TextAccess p base coreRV64StackMove.size
  /-- The allocator entry is executable. -/
  entry : TextAccess p (base + 0x210bc0) coreRV64OperatorNew.size
  /-- The caller reserves the stack helper frame immediately below its stack pointer. -/
  stack : r 2 = sp + 112
  /-- The stack remains ABI aligned at the nested call. -/
  aligned : sp.toNat % 16 = 0
  /-- The return address has a clear low bit. -/
  link : r 1 &&& ~~~1 = r 1
  /-- The caller reserves the frame across allocation. -/
  frame : Span live sp 112
  /-- The frame admits all register reloads. -/
  read : Span p.readable sp 112
  /-- The frame admits all spills. -/
  write : Span p.writable sp 112
  /-- The relocated pointer to the guard can be read after the first save. -/
  cell : DataAccess p.readable (base + 0x6bcf4a#64) 8 ∧
    readLE m (base + 0x6bcf4a#64) 8 = guard ∧ DisjointRead sp 112 (base + 0x6bcf4a#64) 8
  /-- The size constants are available when the linked stack is empty. -/
  inv : Text.Mapped (base + 0x2ac97a#64) coreRV64InverseThree m ∧
    DataAccess p.readable (base + 0x2ac97a#64) 8 ∧
    DisjointRead sp 112 (base + 0x2ac97a#64) coreRV64InverseThree.size
  /-- The maximum element count is checked before allocation. -/
  maximum : Text.Mapped (base + 0x2af80a#64) coreRV64VectorMax m ∧
    DataAccess p.readable (base + 0x2af80a#64) 8 ∧
    DisjointRead sp 112 (base + 0x2af80a#64) coreRV64VectorMax.size
  /-- The stack and source header occupy separate live ranges outside the private frame. -/
  stackVec : Span live (r 10) 24 ∧ Span p.readable (r 10) 24 ∧ Span p.writable (r 10) 24 ∧
    (r 10).toNat % 8 = 0 ∧ DisjointRead sp 112 (r 10) 24 ∧ DisjointRead (r 10) 24 (r 11) 24
  /-- The helper can read and clear the source header. -/
  source : Span live (r 11) 24 ∧ Span p.readable (r 11) 24 ∧ Span p.writable (r 11) 24 ∧
    (r 11).toNat % 8 = 0 ∧ DisjointRead sp 112 (r 11) 24
  /-- The guard remains live outside the frame and both headers. -/
  key : Span live guard 8 ∧ DataAccess p.readable guard 8 ∧ readLE m guard 8 = canary ∧
    DisjointRead sp 112 guard 8 ∧ DisjointRead (r 10) 24 guard 8 ∧ DisjointRead (r 11) 24 guard 8

private theorem Saved.after (saved : Saved m sp canary r)
    (same : ∀ off : Word, 24 ≤ off.toNat → off.toNat + 8 ≤ 112 →
      readLE out (sp + off) 8 = readLE m (sp + off) 8) : Saved out sp canary r := by
  simp (disch := decide) only [Saved, same]
  exact saved

private theorem Across.after {s t : State} (prior : Across sp guard r s.regs)
    (resumed : GetOp.Resumes live s t) : Across sp guard r t.regs := by
  obtain ⟨_, keep, _⟩ := resumed
  simp (disch := decide) only [Across, Kept, keep]
  exact prior

/-- A new 24-byte allocation is separate from all bytes that were already live. -/
def Allocation (live : Word → Prop) (p : Permissions) (ptr : Word) : Prop :=
  Heap.Fresh live p.readable p.writable 0 0 ptr 24

/-- A reached request for one stack element succeeds with fresh storage
and preserves both the integer ABI and the caller's live bytes. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (entry : State) : Prop :=
  ∀ s, CheckedTrace p entry s → s.pc = base + 0x210bc0 →
    Text.Mapped s.pc coreRV64OperatorNew s.mem → TextAccess p s.pc coreRV64OperatorNew.size →
    s.regs 2 = sp → sp.toNat % 16 = 0 → s.regs 1 = base + 314 → s.regs 10 = 24 →
    ∃ t, response s = some t ∧ GetOp.Resumes live s t ∧ Allocation live p (t.regs 10)

/-- The destination stack holds one vector. The source header is empty.
Every other live read outside the private stack retains its original value. -/
def Returned (live : Word → Prop) (p : Permissions) (r : Nat → Word) (sp : Word)
    (m : Memory) (buf finish limit fresh : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ Allocation live p fresh ∧
  Output.Header t.mem (r 11) 0 0 0 ∧ Output.Header t.mem fresh buf finish limit ∧
  Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
  ∀ a j, Span live a j → DisjointRead sp 112 a j → DisjointRead (r 10) 24 a j →
    DisjointRead (r 11) 24 a j → readLE t.mem a j = readLE m a j

variable {last limit : Word}

private theorem resume (env : Inputs p live m r base sp guard canary)
    (source : Output.Header m (r 11) buf last limit)
    (saved : Saved out sp canary r) (back : readLE out (sp + 8) 8 = r 11)
    (kept : Heap.Preserved live sp 112 m out)
    (across : Across sp guard r regs) (fresh : Allocation live p (regs 10)) :
    Returns p ⟨base + 314, regs, out⟩ (Returned live p r sp m buf last limit (regs 10)) := by
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  have mapped := (env.code.after kept).mapped
  obtain ⟨sv, sr, sw, sa, sGap, sep⟩ := env.stackVec
  obtain ⟨tv, tr, tw, ta, tGap⟩ := env.source
  obtain ⟨key, valid, val, gap, guardS, guardT⟩ := env.key
  have input := source.after (out := out) (fun i hi =>
    kept _ _ (tv.field i 8 hi) (tGap.field i 8 hi))
  have fa : (regs 10).toNat % 8 = 0 := by have := fresh.2.2.1; omega
  obtain ⟨⟨pc, rs, mem⟩, run, dest, held, installed⟩ :=
    insert mapped env.read aligned sr sw sa tr tw ta fresh.2.1 fa input back across rfl env.exec
  dsimp only at dest held installed
  subst pc mem
  have preserve (a : Word) (j : Nat) (range : Span live a j)
      (st : DisjointRead (r 10) 24 a j) (tmp : DisjointRead (r 11) 24 a j) :
      readLE (result out (r 10) (r 11) (regs 10) buf last limit) a j = readLE out a j :=
    result_read st tmp (Heap.Fresh.apart fresh range) out buf last limit
  have good := (preserve _ _ key guardS guardT).trans ((kept _ _ key gap).trans val)
  have unchanged := saved.after (out := result out (r 10) (r 11) (regs 10) buf last limit)
    (fun off _ hi => preserve _ _ (by simpa using env.frame.field off.toNat 8 hi)
      (by simpa using sGap.flip.field off.toNat 8 hi)
      (by simpa using tGap.flip.field off.toNat 8 hi))
  apply Returns.prepend run
  obtain ⟨before, after, path, ret, step, link, restored, same⟩ :=
    cleanup (run.mapped mapped env.exec.2) env.read aligned env.stack env.link
      valid good unchanged held env.exec
  refine ⟨before, after, path, ret, step, link, restored, fresh, ?_⟩
  rw [same]
  obtain ⟨cleared, moved, stack⟩ :=
    headers sep (fresh.1.apart sv) (fresh.1.apart tv) out buf last limit
  exact ⟨cleared, moved, stack, fun a j range safe st tmp =>
    (preserve a j range st tmp).trans (kept _ _ range safe)⟩

/-- Moving a byte vector into an initially null stack makes exactly one
request for 24 bytes. After a successful response the linked helper
returns with one element in the stack, the original source empty and
the caller's preserved registers and disjoint live memory intact. -/
theorem returns_first (env : Inputs p live m r base sp guard canary)
    (empty : Output.Header m (r 10) 0 0 0)
    (source : Output.Header m (r 11) buf last limit)
    (runtime : Runtime p live response base sp ⟨base, r, m⟩) :
    ∃ s t, CheckedTrace p ⟨base, r, m⟩ s ∧
      s.pc = base + 0x210bc0 ∧ Text.Mapped s.pc coreRV64OperatorNew s.mem ∧
      TextAccess p s.pc coreRV64OperatorNew.size ∧ s.regs 2 = sp ∧
      s.regs 1 = base + 314 ∧ s.regs 10 = 24 ∧
      response s = some t ∧ GetOp.Resumes live s t ∧
      Returns p t (Returned live p r sp m buf last limit (t.regs 10)) := by
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨cell, ptr, cellSafe⟩ := env.cell
  obtain ⟨_, valid, value, guardSafe, _⟩ := env.key
  obtain ⟨_, sr, _, sa, gap, _⟩ := env.stackVec
  obtain ⟨⟨pc, rs, mem⟩, entry, dest, pending, frame, saved⟩ :=
    start env.code.mapped env.code.apart env.write aligned env.stack sr sa empty gap
      cell ptr cellSafe valid value guardSafe env.exec
  dsimp only at dest pending frame saved
  subst pc
  obtain ⟨inv, invRead, invGap⟩ := env.inv
  obtain ⟨limitImage, limitRead, limitGap⟩ := env.maximum
  have null : readLE mem (r 10) 8 = 0 :=
    (frame _ _ (by simpa using gap.field 0 8 (by decide))).trans empty.1
  have vec : DataAccess p.readable (r 10) 8 :=
    ⟨sa, by simpa using sr.field 0 8 (by decide)⟩
  obtain ⟨s, call, target, link, size, across, slot⟩ :=
    request (entry.mapped env.code.mapped env.exec.2) env.code.apart env.write aligned vec null
      (frame.mapped invGap inv) invRead (frame.mapped limitGap limitImage) limitRead
      pending env.exec
  have path : CheckedTrace p ⟨base, r, m⟩ s := entry.trans call
  have image : Text.Mapped s.pc coreRV64OperatorNew s.mem := by
    rw [target]
    exact path.mapped env.alloc.mapped env.entry.2
  have exec : TextAccess p s.pc coreRV64OperatorNew.size := target.symm ▸ env.entry
  obtain ⟨t, reply, resumed, fresh⟩ :=
    runtime s path target image exec across.1.1 env.aligned link size
  refine ⟨s, t, path, target, image, exec, across.1.1, link, size, reply, resumed, ?_⟩
  have before : Framed m s.mem sp 112 := by rw [slot]; exact Framed.write (by decide) frame
  have kept := (Heap.of_framed (live := live) before).respond resumed.2.2
  have arg : readLE t.mem (sp + 8) 8 = r 11 := by
    erw [resumed.2.2.read (env.frame.field 8 8 (by decide)), slot, readLE_store64]
  have restored := saved.after (out := t.mem) (by
    intro off lo hi
    have area : Span live (sp + off) 8 := by simpa using env.frame.field off.toNat 8 hi
    rw [resumed.2.2.read area, slot]
    apply DisjointRead.read_store
    intro i lt
    rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm sp, BitVec.add_sub_cancel,
      BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 by rfl]
    omega)
  have held := Across.after across resumed
  have back := resumed.1.trans link
  obtain ⟨pc, regs, out⟩ := t
  dsimp only at back held kept fresh restored arg ⊢
  subst pc
  exact resume env source restored arg kept held fresh

/-- If the source contains live bytes disjoint from the frame and both
caller headers, the first element contains those same bytes on return. -/
theorem Returned.holds {fresh : Word} {data : List UInt8} {t : State}
    (h : Returned live p r sp m buf (buf + Tokenizer.word data.length) limit fresh t)
    (src : Output.Holds m (r 11) buf limit data)
    (payload : Span live buf data.length)
    (frame : DisjointRead sp 112 buf data.length)
    (stack : DisjointRead (r 10) 24 buf data.length)
    (input : DisjointRead (r 11) 24 buf data.length) :
    Output.Holds t.mem fresh buf limit data := by
  obtain ⟨_, _, _, _, moved, _, keep⟩ := h
  refine ⟨moved, ?_⟩
  intro i hi
  have same := keep _ _ (payload.field i 1 (by omega)) (frame.field i 1 (by omega))
    (stack.field i 1 (by omega)) (input.field i 1 (by omega))
  rw [readByte, readByte] at same
  apply Eq.trans _ (src.2 i hi)
  simpa [Tokenizer.word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

end BtcLean.Impl.ISA.RV64.StackMove
