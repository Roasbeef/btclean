import BtcLean.Impl.ISA.X86.InterpreterNipCode
import BtcLean.Impl.ISA.X86.InterpreterShuffle

/-!
  # OP_NIP on x86-64

  Checked claims:
  * `nipRuns`: OP_NIP has the result of the reference and makes no request
    for storage. The block of the removed element is released. If an element
    is missing it fails with the status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out head : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {front : List StackRow} {a b : StackRow}

/-- After the first moves the stack has the top element below an empty one,
and the block of the removed element is temporary. -/
private theorem Stage.nipped (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap (front ++ [a, b]) [])
    (at_ : head = out + word (24 * front.length))
    (keep : Changes ((head, 48) :: spots E.sp []) m heap)
    (fields : HeaderOf heap head b ∧ HeaderOf heap (head + 24#64) noRow) :
    Stage H S base start E mine k heap n old room last out cap (front ++ [b, noRow]) a.blocks := by
  have fits := h.stack.fits
  rw [List.length_append, show [a, b].length = 2 from rfl] at fits
  have small := h.stack.small
  have away : Clear ((head, 48) :: spots E.sp []) (E.vec + 8#64) 8 :=
    .apart (r := (E.vec + 8#64, 8)) (List.forall_mem_singleton.mpr
      (at_ ▸ (h.headerAway fixed (j := 2) (by decide) fits).1.mono (vecEnd E)).symm)
  refine h.retop (os := []) fixed (j := 2) (by omega) fits at_ (keep.mono ?_) (by simp) (by simp)
    (fun i lt => ?_) ?_ ?_ (by simp) ?_ ?_
  · simp [spots]
  · match i, lt with
    | 0, _ => simpa [word] using fields.1
    | 1, _ => simpa [word] using fields.2
  · exact List.forall_mem_cons.mpr ⟨h.holds b (by simp), by simp [holds_none]⟩
  · rw [keep.read away, h.stack.last, List.length_append]
    rfl
  · exact List.forall_mem_cons.mpr ⟨h.short b (by simp), by simp⟩
  · simpa [rowBlocks, StackRow.blocks, scriptBlocks_none] using List.perm_append_comm

/-- OP_NIP. -/
theorem nipRuns : StackGrows 0 0x77 := by
  refine StackGrows.shuffle .nip 2 (pc := 6914) (fun b frame few => nipFew b frame few)
    nipExit (by decide) rfl (fun _ _ _ _ => rfl) (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
  intro p H lib S base start fs E mine k n old room last out cap front mid u post fixed h site size
    few done
  replace h := h.fewer
  match mid, size with
  | [a, b], _ => ?_
  obtain ⟨head, at_, heads, body⟩ := h.tops fixed
  have ha := heads 0 (by simp)
  have hb := heads 1 (by simp)
  have result := done (stackItems (front ++ [b]))
    (by simp [stackItems, Script.Interpreter.shuffle])
  simp only [HeaderOf, List.getElem_cons_zero, List.getElem_cons_succ, word, Nat.mul_zero,
    Nat.mul_one, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at ha hb
  have holdA := h.holds a (by simp)
  -- the end of the stack moves, and the loop goes on
  have finish (v : State) (stage : Stage H S base start E mine k v.mem n old room last out cap
      (front ++ [b, noRow]) []) (df : v.directionFlag = false) (run : ∃ t, CheckedTrace p v t ∧
        Restacked fs E.sp E.script E.altLast E.altFirst (front.length + 1) t ∧
        Changes ((E.vec + 8#64, 8) :: spots E.sp []) v.mem t.mem ∧
        readLE t.mem (E.vec + 8#64) 8 = head + 24#64) :
      Served p lib post v := by
    obtain ⟨t, path, moved, keep, end_⟩ := run
    have cut := Stage.cut (front := front ++ [b]) (j := 1) fixed (by simpa using stage) one_ne_zero
      keep (by simp) (by simp) (by
        rw [end_, at_, BitVec.add_assoc, List.length_append, List.length_singleton]
        exact congrArg (out + ·) (Counts.add (24 * front.length) 24))
    exact .code path (moved.checking (by simp) (path.direction.trans df) cut result)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, keep, ⟨h0, h1, h2, h3, h4, h5⟩, rest⟩ :=
    nipMove (f := f) (fs := fsU) body top frame at_ ha.1 ha.2.2 hb.1 hb.2.1 hb.2.2
  have stage := h.nipped fixed at_ keep ⟨⟨h0, h1, h2⟩, by simpa [HeaderOf, word, BitVec.add_assoc]
    using ⟨h3, h4, h5⟩⟩
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases none : a.ptr = 0#64
  · rw [ite_eq_left none] at rest
    obtain ⟨pcT, tlsT, topT, frameT, scriptT, r0, r2, same⟩ := rest
    have free : a.blocks = [] := by simp [StackRow.blocks, scriptBlocks, holdA.null.mpr none]
    rw [free] at stage
    have body' := stage.body fixed
    have ends := stage.exits fixed
    rw [List.length_append] at body'
    obtain ⟨pc', r', f', m', fs'⟩ := t
    dsimp only at *
    subst pcT tlsT same
    obtain ⟨-, z, path', moved, keep', end_⟩ := nipEnd (f := f') (fs := fs') body' ends topT
      (frameT.trans frame) at_ r0 r2 h3
    exact finish _ stage dfT ⟨z, path', (scriptT.trans script) ▸ moved, keep', end_⟩
  · rw [ite_eq_right none] at rest
    obtain ⟨call, dst, count⟩ := rest
    have linked := stage.changes fixed (link_changes call) (by decide) (by decide)
    have some : a.cap ≠ 0 := fun eq => none (holdA.null.mp eq)
    rw [StackRow.blocks, blocks_some some] at linked
    refine linked.destroy fixed call dfT (by decide) dst count (by have := holdA.small; omega)
      fun v siteV _ stageV => ?_
    have body' := stageV.body fixed
    have ends := stageV.exits fixed
    obtain ⟨_, rfl, headsV, -⟩ := stageV.tops fixed
    have h3' : readLE v.mem (head + 24#64) 8 = 0#64 := at_ ▸ (headsV 1 (by simp)).1
    rw [List.length_append] at body'
    have dfV := siteV.direction
    have kept := siteV.kept
    rw [calleeSaved_all] at kept
    obtain ⟨pc', r', f', m', fs'⟩ := v
    obtain ⟨pcV, topV, -, tlsV, -⟩ := siteV
    dsimp only at *
    subst pcV tlsV
    obtain ⟨-, z, path', moved, keep', end_⟩ := nipBack (f := f') (fs := fs') body' ends topV
      (kept.2.1.trans frame) at_ h3'
    exact finish _ stageV dfV ⟨z, path', (kept.2.2.1.trans script) ▸ moved, keep', end_⟩

end BtcLean.Impl.ISA.X86.Interpreter
