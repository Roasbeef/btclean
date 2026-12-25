import BtcLean.Impl.ISA.RV64.CoreEvalLeave

/-!
  # EvalScript on an empty script on RV64

  A native SegWit input has an empty unlocking script. The prologue then
  skips the loop and its counters. It stores the status for success and goes
  to the common exit.

  Checked claims:
  * The call succeeds and leaves the script stack as it is.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptError)
open BtcLean.Secp256k1 (Point)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {cell exec out : Word} {E : EvalCall} {mine : List (Word × Nat)} {k cap : Nat}
  {rows : List StackRow} {u : State} {post : State → Prop}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- EvalScript accepts the empty script and keeps the stack. -/
theorem evalEmpty (fixed : EvalFixed p H lib S base u.mem cell E)
    (entry : EvalEntry p H S base E exec out cap rows mine k u)
    (services : Services p H lib S base encode pair) (empty : E.code = [])
    (next : ∀ v, EvalDone p H S base u.mem E mine k (.ok (stackItems rows)) out cap rows v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  refine entry.opens fixed services fun t start regs total _ _ cells => ?_
  have none : E.data + word E.code.length = E.data := by simp [empty, word]
  have write : DataAccess p.writable E.err 4 :=
    ⟨fixed.errEven, span_part fixed.ses.write fixed.errInside fixed.ses.gap⟩
  have hit {heap : Memory} (cells : Cells heap E.sp (openCells E u.regs)) (o : Word) (i : Nat)
      (v : Word) (mem : (o, i, v) ∈ openCells E u.regs) : readLE heap (E.sp + o) i = v :=
    cells _ mem
  obtain ⟨r2, r3, r4, -, -, r19, -, -, r27⟩ := regs
  obtain ⟨pcT, r, m⟩ := t
  dsimp only at total cells r2 r3 r4 r19 r27
  obtain ⟨t1, path1, pc1, kept1, r25, r26, r8, same1⟩ := enterEmpty
    (fixed.linked.work fixed.ses (entry.holds fixed.toEvalCaller total).2.1) room r2 start
    (r27.trans none) r19
    (hit cells 336#64 8 0 (by simp [openCells, scriptCells]))
    (hit cells 344#64 8 0 (by simp [openCells, scriptCells])) write
  have keep : Changes [(E.err, 4)] m t1.mem := by
    rw [same1]
    exact storeLE_changes
  replace total := total.trans (keep.parts (List.forall_mem_singleton.mpr
    ⟨(E.err, 4), by simp [entryRanges], .refl⟩))
  have fit : ∀ o ∈ cellSlots (openCells E u.regs), (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by
    simp only [openCells, openedCells, scriptCells, cellSlots, List.map_append, List.map_cons,
      List.map_nil]
    decide
  replace cells := cells.changes keep (List.forall_mem_singleton.mpr fun q mem =>
    (fixed.errApart.mono (E.slots fit q mem)).symm)
  have status : readLE t1.mem E.err 4 = 0 := by
    rw [same1, X86.StackReads.four]
    decide
  have linked := fixed.linked.work fixed.ses (entry.holds fixed.toEvalCaller total).2.1
  replace r2 := (kept1 2 (by simp)).trans r2
  replace r3 := (kept1 3 (by simp)).trans r3
  replace r4 := (kept1 4 (by simp)).trans r4
  obtain ⟨pcT, r1, m1⟩ := t1
  dsimp only at *
  subst pc1
  obtain ⟨t2, path2, pc2, regs2, mem2⟩ := exitStart linked r25 r26
  rw [ite_eq_left rfl] at pc2
  obtain ⟨pcT, q, m2⟩ := t2
  dsimp only at *
  subst pc2 mem2 regs2
  obtain ⟨t3, path3, mem3, kept3, reached⟩ := exitOuter (old := 0) (room := 0) linked room r2 r25
    ((hit cells 352#64 8 0 (by simp [openCells, scriptCells])).trans (by simp [word]))
  rw [ite_eq_left rfl] at reached
  obtain ⟨pcT, q3, m3⟩ := t3
  dsimp only at *
  subst reached mem3
  exact .code (path1.trans (path2.trans path3)) (entry.leaves (result := .ok (stackItems rows))
    fixed.toEvalCaller total
    (fun v mem => cells v (List.mem_append_left _ (List.mem_append_left _ mem)))
    (hit cells 312#64 8 0 (by simp [openCells, scriptCells]))
    (hit cells 328#64 8 0 (by simp [openCells, scriptCells]))
    ((kept3 2 (by simp)).trans r2) ((kept3 3 (by simp [CoreSha.saved])).trans r3)
    ((kept3 4 (by simp [CoreSha.saved])).trans r4)
    ((kept3 8 (by simp [CoreSha.saved])).trans r8) status (fun _ eq => by cases eq; rfl) next)

end BtcLean.Impl.ISA.RV64.CoreEval
