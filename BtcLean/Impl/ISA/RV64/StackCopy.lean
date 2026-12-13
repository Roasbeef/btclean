import BtcLean.Impl.ISA.RV64.StackCopyData
import BtcLean.Impl.ISA.RV64.StackMove

/-!
  # Returning the first empty RV64 stack element

  The helper inserts at the end of an unallocated stack. The source
  has equal cursors and stays untouched. Only the reached request for
  one element crosses the allocator boundary.

  Checked claims:
  * The mapped operator new receives the 24-byte request before
    the helper reads either cursor of the source vector.
  * The helper returns with one empty element and restores the caller.
  * All live reads outside the helper frame and stack header survive.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {r regs : Nat → Word} {m out : Memory} {base sp guard canary : Word}

/-- The caller supplies the mapped functions, stack space, initialized guard
and a readable source vector. The live set identifies bytes that operator
new must preserve, including the stack helper frame. -/
structure Inputs (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base sp guard canary : Word) : Prop where
  /-- The stack helper is mapped outside the private frame. -/
  code : Heap.Image live sp 112 m base coreRV64StackCopy
  /-- The checked call destination contains the pinned operator new. -/
  alloc : Heap.Image live sp 112 m (base + 0x25ae10) coreRV64OperatorNew
  /-- Fetches are permitted throughout the stack helper. -/
  exec : TextAccess p base coreRV64StackCopy.size
  /-- The allocator entry is executable. -/
  entry : TextAccess p (base + 0x25ae10) coreRV64OperatorNew.size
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
  cell : DataAccess p.readable (base + 0x70719a#64) 8 ∧
    readLE m (base + 0x70719a#64) 8 = guard ∧ DisjointRead sp 112 (base + 0x70719a#64) 8
  /-- The size constants are available when the linked stack is empty. -/
  inv : Text.Mapped (base + 0x2f6bca#64) coreRV64InverseThree m ∧
    DataAccess p.readable (base + 0x2f6bca#64) 8 ∧
    DisjointRead sp 112 (base + 0x2f6bca#64) coreRV64InverseThree.size
  /-- The maximum element count is checked before allocation. -/
  maximum : Text.Mapped (base + 0x2f9a5a#64) coreRV64VectorMax m ∧
    DataAccess p.readable (base + 0x2f9a5a#64) 8 ∧
    DisjointRead sp 112 (base + 0x2f9a5a#64) coreRV64VectorMax.size
  /-- The stack header stays live across the call and admits the update. -/
  stackVec : Span live (r 10) 24 ∧ Span p.readable (r 10) 24 ∧ Span p.writable (r 10) 24 ∧
    (r 10).toNat % 8 = 0 ∧ DisjointRead sp 112 (r 10) 24
  /-- The insertion point is the end of the empty stack. -/
  point : r 11 = 0
  /-- The original source vector stays readable across the allocation. -/
  source : Span live (r 12) 24 ∧ Span p.readable (r 12) 24 ∧ (r 12).toNat % 8 = 0 ∧
    DisjointRead sp 112 (r 12) 24 ∧ DisjointRead (r 10) 24 (r 12) 24
  /-- The guard stays live outside the frame and stack header. -/
  key : Span live guard 8 ∧ DataAccess p.readable guard 8 ∧ readLE m guard 8 = canary ∧
    DisjointRead sp 112 guard 8 ∧ DisjointRead (r 10) 24 guard 8

private theorem Saved.after (saved : Saved m sp canary r)
    (same : ∀ off : Word, off.toNat + 8 ≤ 112 →
      readLE out (sp + off) 8 = readLE m (sp + off) 8) : Saved out sp canary r := by
  simp (disch := decide) only [Saved, same]
  exact saved

private theorem Across.after {s t : State} (prior : Across sp guard r s.regs)
    (resumed : GetOp.Resumes live s t) : Across sp guard r t.regs := by
  obtain ⟨_, keep, _⟩ := resumed
  simp (disch := decide) only [Across, Kept, keep]
  exact prior

open StackMove (Allocation)

/-- A reached request for one stack element succeeds with fresh storage
and preserves both the integer ABI and the caller's live bytes. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (entry : State) : Prop :=
  ∀ s, CheckedTrace p entry s → s.pc = base + 0x25ae10 →
    Text.Mapped s.pc coreRV64OperatorNew s.mem → TextAccess p s.pc coreRV64OperatorNew.size →
    s.regs 2 = sp → sp.toNat % 16 = 0 → s.regs 1 = base + 446 → s.regs 10 = 24 →
    ∃ t, response s = some t ∧ GetOp.Resumes live s t ∧ Allocation live p (t.regs 10)

/-- The new stack has one empty element, the source retains its
original header and the caller regains its saved registers. -/
def Returned (live : Word → Prop) (p : Permissions) (r : Nat → Word) (sp : Word)
    (m : Memory) (fresh : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ Allocation live p fresh ∧
  Output.Header t.mem fresh 0 0 0 ∧ Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
  ∀ a j, Span live a j → DisjointRead sp 112 a j → DisjointRead (r 10) 24 a j →
    readLE t.mem a j = readLE m a j

private theorem resume (env : Inputs p live m r base sp guard canary)
    (source : readLE m (r 12 + 8) 8 = readLE m (r 12) 8)
    (saved : Saved out sp canary r) (kept : Heap.Preserved live sp 112 m out)
    (across : Across sp guard r regs) (fresh : Allocation live p (regs 10)) :
    Returns p ⟨base + 446, regs, out⟩ (Returned live p r sp m (regs 10)) := by
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  have mapped := (env.code.after kept).mapped
  obtain ⟨sv, _, sw, sa, sGap⟩ := env.stackVec
  obtain ⟨tv, tr, ta, tGap, _⟩ := env.source
  obtain ⟨key, valid, val, gap, guardS⟩ := env.key
  have input : readLE out (r 12 + 8) 8 = readLE out (r 12) 8 := by
    have head : Span live (r 12) 8 := by simpa using tv.field 0 8 (by decide)
    erw [kept _ _ (tv.field 8 8 (by decide)) (tGap.field 8 8 (by decide)),
      kept _ _ head (by simpa using tGap.field 0 8 (by decide))]
    exact source
  have fa : (regs 10).toNat % 8 = 0 := by have := fresh.2.2.1; omega
  obtain ⟨⟨pc, rs, mem⟩, run, dest, held, installed⟩ :=
    insert mapped sw sa tr ta fresh.2.1 fa input across rfl env.exec
  dsimp only at dest held installed
  subst pc mem
  have preserve (a : Word) (j : Nat) (range : Span live a j) (st : DisjointRead (r 10) 24 a j) :
      readLE (result out (r 10) (regs 10)) a j = readLE out a j :=
    result_read st (Heap.Fresh.apart fresh range) out
  have good := (preserve _ _ key guardS).trans ((kept _ _ key gap).trans val)
  have unchanged := saved.after (out := result out (r 10) (regs 10))
    (fun off hi => preserve _ _ (by simpa using env.frame.field off.toNat 8 hi)
      (by simpa using sGap.flip.field off.toNat 8 hi))
  apply Returns.prepend run
  obtain ⟨before, after, path, ret, step, link, restored, same⟩ :=
    cleanup (run.mapped mapped env.exec.2) env.read aligned env.stack env.link
      valid good unchanged held env.exec
  refine ⟨before, after, path, ret, step, link, restored, fresh, ?_⟩
  rw [same]
  obtain ⟨cleared, stack⟩ := headers (fresh.1.apart sv) out
  exact ⟨cleared, stack, fun a j range safe st =>
    (preserve a j range st).trans (kept _ _ range safe)⟩

/-- Before reading the source, the helper allocates one 24-byte
element. The allocator returns fresh storage and preserves the caller's
save area and the live reads outside the helper frame. -/
theorem reserve (env : Inputs p live m r base sp guard canary)
    (empty : Output.Header m (r 10) 0 0 0)
    (runtime : Runtime p live response base sp ⟨base, r, m⟩) :
    ∃ s t, CheckedTrace p ⟨base, r, m⟩ s ∧
      s.pc = base + 0x25ae10 ∧ Text.Mapped s.pc coreRV64OperatorNew s.mem ∧
      TextAccess p s.pc coreRV64OperatorNew.size ∧ s.regs 2 = sp ∧
      s.regs 1 = base + 446 ∧ s.regs 10 = 24 ∧
      response s = some t ∧ GetOp.Resumes live s t ∧
      t.pc = base + 446 ∧ Saved t.mem sp canary r ∧ Heap.Preserved live sp 112 m t.mem ∧
      Across sp guard r t.regs ∧ Allocation live p (t.regs 10) := by
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨cell, ptr, cellSafe⟩ := env.cell
  obtain ⟨_, valid, value, guardSafe, _⟩ := env.key
  obtain ⟨_, sr, _, sa, gap⟩ := env.stackVec
  obtain ⟨inv, invRead, invGap⟩ := env.inv
  obtain ⟨maximum, maxRead, maxGap⟩ := env.maximum
  obtain ⟨⟨pc, rs, mem⟩, entry, dest, pending, frame, saved⟩ :=
    start env.code.mapped env.code.apart env.write aligned env.stack sr sa empty gap
      env.point inv invRead maximum maxRead invGap maxGap cell ptr cellSafe
      valid value guardSafe env.exec
  dsimp only at dest pending frame saved
  subst pc
  obtain ⟨s, call, target, link, size, across, same⟩ :=
    request (entry.mapped env.code.mapped env.exec.2) pending env.exec
  have path : CheckedTrace p ⟨base, r, m⟩ s := entry.trans call
  have image : Text.Mapped s.pc coreRV64OperatorNew s.mem := by
    rw [target]
    exact path.mapped env.alloc.mapped env.entry.2
  have exec : TextAccess p s.pc coreRV64OperatorNew.size := target.symm ▸ env.entry
  obtain ⟨t, reply, resumed, fresh⟩ :=
    runtime s path target image exec across.1.1 env.aligned link size
  refine ⟨s, t, path, target, image, exec, across.1.1, link, size, reply, resumed, ?_⟩
  have before : Framed m s.mem sp 112 := same.symm ▸ frame
  have kept := (Heap.of_framed (live := live) before).respond resumed.2.2
  have restored := saved.after (out := t.mem) (by
    intro off hi
    have area : Span live (sp + off) 8 := by simpa using env.frame.field off.toNat 8 hi
    rw [resumed.2.2.read area, same])
  have held := Across.after across resumed
  have back := resumed.1.trans link
  exact ⟨back, restored, kept, held, fresh⟩

/-- Inserting an empty byte range into an unallocated stack makes one
24-byte request. The linked helper returns with a single empty element,
the saved caller registers and all disjoint live memory intact. -/
theorem returns_first (env : Inputs p live m r base sp guard canary)
    (empty : Output.Header m (r 10) 0 0 0)
    (source : readLE m (r 12 + 8) 8 = readLE m (r 12) 8)
    (runtime : Runtime p live response base sp ⟨base, r, m⟩) :
    ∃ s t, CheckedTrace p ⟨base, r, m⟩ s ∧
      s.pc = base + 0x25ae10 ∧ Text.Mapped s.pc coreRV64OperatorNew s.mem ∧
      TextAccess p s.pc coreRV64OperatorNew.size ∧ s.regs 2 = sp ∧
      s.regs 1 = base + 446 ∧ s.regs 10 = 24 ∧
      response s = some t ∧ GetOp.Resumes live s t ∧
      Returns p t (Returned live p r sp m (t.regs 10)) := by
  obtain ⟨s, t, path, target, image, exec, top, link, size, reply, resumed,
    back, restored, kept, held, fresh⟩ := reserve env empty runtime
  refine ⟨s, t, path, target, image, exec, top, link, size, reply, resumed, ?_⟩
  obtain ⟨pc, regs, out⟩ := t
  dsimp only at back held kept fresh restored ⊢
  subst pc
  exact resume env source restored kept held fresh

end BtcLean.Impl.ISA.RV64.StackCopy
