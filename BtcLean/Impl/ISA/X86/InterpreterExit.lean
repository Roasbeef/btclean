import BtcLean.Impl.ISA.X86.InterpreterExitCode
import BtcLean.Impl.ISA.X86.InterpreterLoop

/-!
  # EvalScript returns to its caller

  The exit releases the last payload. The caller then owns the script stack
  with all of its blocks, whatever the result was.

  Checked claims:
  * The return value and the status are those of the reference result.
  * After a success the vector holds the reference stack.
  * The callee-saved registers and the stack pointer are restored.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ScriptError)
open StackBlock (spots)

/-- The return value for a reference result. -/
def verdictWord {α : Type} : Except ScriptError α → Word
  | .ok _ => 1
  | .error _ => 0

/-- The status for a reference result. -/
def statusOf {α : Type} : Except ScriptError α → Word
  | .ok _ => 0
  | .error e => (Spend.statusCode e).zeroExtend 64

/-- The state of the caller after EvalScript. The result is the reference
stack or the reference error. -/
structure EvalDone (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (E : EvalCall) (mine : List (Word × Nat)) (k : Nat)
    (result : Except ScriptError (List (List UInt8))) (out : Word) (cap : Nat)
    (rows : List StackRow) (v : State) : Prop where
  /-- The return. -/
  site : CallSite (E.sp + 1856#64) fs E.g E.back v
  /-- The return value, which is one byte. -/
  value : (v.regs 0).truncate 8 = (verdictWord result).truncate 8
  /-- The status word. -/
  status : readLE v.mem E.err 4 = statusOf result
  /-- The contents of the script stack after a success. -/
  items : ∀ stack, result = .ok stack → stackItems rows = stack
  /-- The script stack. -/
  stack : StackVector v.mem E.vec out cap rows
  /-- Its elements are short. -/
  short : ∀ row ∈ rows, row.bytes.length ≤ 520
  /-- The storage. -/
  work : HeapWork H S base v.mem (stackBlocks out cap rows ++ mine) k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H E.ranges start v.mem news ∧ ∀ b ∈ stackBlocks out cap rows, b ∈ news

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8} {rows : List StackRow}
  {u : State} {post : State → Prop} {result : Except ScriptError (List (List UInt8))}

/-- The epilogue in terms of the caller's state. -/
private theorem leave (fixed : EvalFixed p H lib S base start fs E)
    (cells : Cells u.mem E.sp E.cells) (stack : StackVector u.mem E.vec out cap rows)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine) k)
    (trail : ∃ news, HeapTrail H E.ranges start u.mem news ∧
      ∀ b ∈ stackBlocks out cap rows, b ∈ news)
    (pc : u.pc = evalEntry + 1438) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (frame : u.regs 5 = E.sp + 1840#64)
    (value : (u.regs 14).truncate 8 = (verdictWord result).truncate 8)
    (status : readLE u.mem E.err 4 = statusOf result)
    (items : ∀ stack, result = .ok stack → stackItems rows = stack)
    (next : ∀ v, EvalDone p H S base start fs E mine k result out cap rows v →
      Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses work
  have room' := fixed.frame.room fixed.ses (by decide)
  have canary := (fixed.ses.canary work).trans fixed.guard
  have at_ (o : Word) (w : Word) (mem : (o, 8, w) ∈ E.cells) : readLE u.mem (E.sp + o) 8 = w :=
    cells _ mem
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, topT, keptT, tlsT, memT, valueT⟩ := exitFrame (g := E.g) linked room'
    frame fixed.ses.tls canary (at_ 1784#64 _ (by simp [EvalCall.cells]))
    (at_ 1800#64 _ (by simp [EvalCall.cells])) (at_ 1808#64 _ (by simp [EvalCall.cells]))
    (at_ 1816#64 _ (by simp [EvalCall.cells])) (at_ 1824#64 _ (by simp [EvalCall.cells]))
    (at_ 1832#64 _ (by simp [EvalCall.cells])) (at_ 1840#64 _ (by simp [EvalCall.cells]))
    (at_ 1848#64 _ (by simp [EvalCall.cells])) fixed.user (f := f)
  have low (x : Word) : ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by
    bv_decide
  exact .code path (next t ⟨⟨pcT, topT, keptT, tlsT, path.direction.trans df⟩,
    by rw [valueT, low, value], memT.symm ▸ status, items, memT.symm ▸ stack, short,
    memT.symm ▸ work, memT.symm ▸ trail⟩)

/-- From the common exit back to the caller. -/
theorem evalExit (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (site : EvalSite fs E (evalEntry + 1344) u) (r13 : u.regs 13 = 0) (r15 : u.regs 15 = 0)
    (value : (u.regs 14).truncate 8 = (verdictWord result).truncate 8)
    (status : readLE u.mem E.err 4 = statusOf result)
    (items : ∀ stack, result = .ok stack → stackItems rows = stack)
    (next : ∀ v, EvalDone p H S base start fs E mine k result out cap rows v →
      Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨news, trail, own⟩ := h.trail
  have listed : ∀ b ∈ stackBlocks out cap rows, b ∈ news := fun b mem =>
    own b (by simp [stageBlocks, mem])
  have stop := h.payload.stop
  rw [BitVec.add_assoc] at stop
  have work := h.work
  simp only [stageBlocks, List.append_nil, List.append_assoc] at work
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, reached⟩ := exitFree linked room' top frame r13 r15 h.payload.first stop
    (f := f) (fs := fsV)
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases null : old = 0
  · rw [ite_eq_left null] at reached
    obtain ⟨pcT, tlsT, topT, frameT, valueT, memT⟩ := reached
    have none : room = 0 := h.payload.null.mpr null
    rw [none, scriptBlocks, ite_eq_left rfl, List.nil_append] at work
    exact leave fixed (memT.symm ▸ h.cells) (memT.symm ▸ h.stack) h.short (memT.symm ▸ work)
      ⟨news, memT.symm ▸ trail, listed⟩ pcT tlsT dfT frameT (valueT ▸ value)
      (memT.symm ▸ status) items next
  · rw [ite_eq_right null] at reached
    obtain ⟨call, block, count⟩ := reached
    have some : room ≠ 0 := fun none => null (h.payload.null.mp none)
    rw [blocks_some some, List.singleton_append] at work
    have keep := link_changes call
    have fit : ∀ o ∈ [((18446744073709551608#64 : Word), 8)],
      (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by decide
    have h1 := h.changes fixed keep (by decide) fit
    have work1 := fixed.frame.changes work keep fit
    have trail1 := trail.changes keep (fixed.frame.owned work fit) fun q mem =>
      ⟨E.range, by simp [EvalCall.ranges], E.slots fit q mem⟩
    have named : (old, room) ∈ news := own _ (by simp [stageBlocks, blocks_some some])
    have small := h.payload.small
    refine destroyBlock fixed.ses fixed.frame (by decide) (by decide) call dfT (by decide) work1
      (by omega) trail1 ⟨E.range, List.mem_cons_self, E.slot _ _ (by decide)⟩
      ⟨_, List.mem_append_right _ named, .refl⟩ block count fun v back keep2 work2 trail2 => ?_
    have outer : Apart (old, room) S := work1.away _ List.mem_cons_self
    have apart := (List.pairwise_cons.mp work1.apart).1
    have below : Part (callRange E.sp) E.range := E.slot 18446744073709547512#64 4096 (by decide)
    have away := h1.away (below.trans fixed.frame.inside)
    have fitCells : ∀ o ∈ cellSlots E.cells, (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by
      simp only [cellSlots, EvalCall.cells, List.map_cons, List.map_nil]
      decide
    have far : ∀ o ∈ [((18446744073709547512#64 : Word), 4096)], ∀ z ∈ cellSlots E.cells,
        SlotsApart o z := by
      simp only [cellSlots, EvalCall.cells, List.map_cons, List.map_nil]
      decide
    have cells := h1.cells.keeps keep2 (fun q mem => work1.owned
        ⟨S, List.mem_cons_self, (E.slots fitCells q mem).trans fixed.frame.inside⟩)
      (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
        ((E.slots fitCells z mem).trans fixed.frame.inside), spots_apart far⟩)
    have stack := h1.stack.after keep2 (h1.work.owned (r := (E.vec, 24))
        ⟨S, List.mem_cons_self, fixed.inside⟩)
      (fun b mem => Heap.block_owned (work1.live b (by simp [mem])))
      (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.inside,
        List.forall_mem_singleton.mpr (fixed.apart.mono below)⟩)
      (List.forall_mem_cons.mpr ⟨h1.stack.apartFront fun b mem => apart b (by simp [mem]),
        List.forall_mem_singleton.mpr away.1⟩)
      (List.forall_mem_cons.mpr ⟨fun b mem => apart b (by simp [stackBlocks, mem]),
        List.forall_mem_singleton.mpr fun b mem => away.2 b (by
          simp [stageBlocks, stackBlocks, mem])⟩)
    have errKept : readLE v.mem E.err 4 = readLE m E.err 4 := by
      refine (keep2.read (h1.work.owned (r := (E.err, 4))
        ⟨S, List.mem_cons_self, fixed.errInside⟩) (Clear.apart (r := (E.err, 4))
          (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.errInside,
            List.forall_mem_singleton.mpr (fixed.errApart.mono below)⟩))).trans
        (keep.read (Clear.apart (r := (E.err, 4)) fun q mem =>
          fixed.errApart.mono (E.slots fit q mem)))
    have kept := back.kept
    rw [calleeSaved_all] at kept
    exact leave fixed cells stack h.short work2 ⟨_, trail2, listed⟩ back.pc back.tls back.direction
      (kept.2.1.trans frame) (kept.2.2.2.2.1 ▸ value) (errKept.trans status) items next

end BtcLean.Impl.ISA.X86.Interpreter
