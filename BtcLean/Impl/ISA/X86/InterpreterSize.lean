import BtcLean.Impl.ISA.X86.InterpreterFailing
import BtcLean.Impl.ISA.X86.InterpreterFrame
import BtcLean.Impl.ISA.X86.InterpreterLoopCode
import BtcLean.Impl.ISA.X86.InterpreterOpcode
import BtcLean.Impl.ISA.X86.InterpreterResume

/-!
  # The end of one step on x86-64

  Every handler that succeeds arrives at the check of the stack size. After
  the check the loop counts the position and looks for more bytes.

  Checked claims:
  * `Between.failed`: a stored status and the jump to the exit agree with an
    error of the reference.
  * `Stepped.handled`: the end of the step has the result of the reference.
  * `Handled.loaded`, `Handled.going`: a handler may also stop at the code
    that counts the elements.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (separatorByte)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState ScriptError)
open BtcLean.Script.Interpreter (checkStackSize)
open StackBlock (spots)

/-- What follows one step that has the result of the reference. After success
the machine is at the top of the loop if there are bytes left, and at the
final check of the conditionals otherwise. The position is `next`. -/
def Stepped (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k next : Nat) : Except ScriptError ExecState → Prop
  | .ok s => ∀ v L,
      EvalSite fs E (if next < E.code.length then evalEntry + 490 else evalEntry + 750) v →
      v.regs 13 = L.altOut + word (24 * L.altRows.length) → v.regs 15 = L.altOut →
      Between H S base start E mine k v.mem s L → Served p lib post v
  | .error e => Handled p H lib post S base start fs E mine k (.error e)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs : Word} {E : EvalCall} {mine : List (Word × Nat)} {k j next : Nat}
  {s : ExecState} {L : Layout} {u t : State} {post : State → Prop} {e : ScriptError}
  {r : Except ScriptError ExecState}

/-- Stores to the status word keep the state. -/
theorem Between.status (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine k m s L) {heap : Memory}
    (keep : Changes [(E.err, 4)] m heap) : Between H S base start E mine k heap s L := by
  have owned : ∀ r ∈ [(E.err, 4)], H.Owned m r.1 r.2 := List.forall_mem_singleton.mpr
    (h.stage.work.owned (r := (E.err, 4)) ⟨S, List.mem_cons_self, fixed.errInside⟩)
  have keeps := Heap.Keeps.changes keep owned
  have side {b : Word × Nat} (mem : b ∈ L.altBlocks) : b ∈ L.blocks ++ (L.altBlocks ++ mine) :=
    List.mem_append_right _ (List.mem_append_left _ mem)
  obtain ⟨news, trail, listed⟩ := h.trail
  exact { h with
    stage := h.stage.status fixed.during keep
    alt := h.alt.keeps keeps (h.stage.work.owned (r := (E.sp + 320#64, 24))
        ⟨S, List.mem_cons_self, fixed.frame.slot 320#64 24 (by decide)⟩)
      (fun b mem => Heap.block_owned (h.stage.work.live b (side mem)))
      (List.forall_mem_singleton.mpr (fixed.errApart.mono (E.slot 320#64 24 (by decide))).symm)
      (List.forall_mem_singleton.mpr fun b mem =>
        ((h.stage.work.away b (side mem)).mono_right fixed.errInside).symm)
    trail := ⟨news, trail.next keeps (List.forall_mem_singleton.mpr
      ⟨(E.err, 4), by simp [EvalCall.ranges], .refl⟩), listed⟩
    held := exec.held h.stage.work keeps (List.forall_mem_singleton.mpr (.inr (.inr (.inl rfl))))
      h.held }

/-- The register part of a failure leads to the exit. -/
theorem Between.failed (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine (k + j) m s L)
    (next : Handled p H lib post S base start fs E mine k (.error e))
    (failed : FailedAt fs E.sp E.script (L.altOut + word (24 * L.altRows.length)) L.altOut
      (storeLE 4 m E.err (word (Spend.statusCode e).toNat)) t)
    (df : t.directionFlag = false) : Served p lib post t := by
  obtain ⟨pc, tls, top, frame, script, r13, r15, r14, same⟩ := failed
  refine next t s L (.inl ⟨⟨pc, top, frame, script, tls, df⟩, r13⟩) r15 r14 ?_
    (same.symm ▸ h.fewer.status fixed exec storeLE_changes)
  rw [same, StackReads.four]
  exact Counts.low (BitVec.isLt _)

/-- The size check leads to the next step. -/
theorem Stepped.handled (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (cursor : E.cursor = E.data + word next) (inside : next ≤ E.code.length)
    (early : ∀ s, r = .ok s → s.opcodePosition < next)
    (done : Stepped p H lib post S base start fs E mine k next (r.bind checkStackSize)) :
    Handled p H lib post S base start fs E mine k r := by
  cases r with
  | error e => exact done
  | ok s =>
    intro v L site r13 r15 r2 h
    have position := early s rfl
    have linked := fixed.linked.work fixed.ses h.stage.work
    have room := fixed.frame.room fixed.ses (by decide)
    have small := fixed.fits
    have bound := fixed.read.1
    have mainFits := h.stage.stack.fits
    have mainSmall := h.stage.stack.small
    have altFits := h.alt.fits
    have altSmall := h.alt.small
    have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
        readLE v.mem (E.sp + o) i = w := h.stage.cells _ mem
    have errAt := cell 152#64 8 E.err (by simp [EvalCall.cells, EvalCall.during])
    have at_ := (cell 184#64 8 E.cursor (by simp [EvalCall.cells, EvalCall.during])).trans cursor
    have stop := cell 144#64 8 E.stop (by simp [EvalCall.cells, EvalCall.during, EvalCall.stop])
    have now := cell 108#64 4 (word s.opcodePosition)
      (by simp [EvalCall.cells, EvalCall.during])
    have total : s.stack.length + s.altStack.length = L.altRows.length + L.rows.length := by
      rw [← h.items, ← h.altItems, stackItems_length, stackItems_length, Nat.add_comm]
    change Stepped p H lib post S base start fs E mine k next (checkStackSize s) at done
    unfold checkStackSize at done
    obtain ⟨pc, q, f, m, fsV⟩ := v
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    by_cases many : 1000 < s.stack.length + s.altStack.length
    · rw [ite_eq_left many] at done
      obtain ⟨-, t, path, failed⟩ := sizeOver (f := f) (fs := fsV) linked room top frame r13 r15 r2
        rfl (by omega) (by omega) (by omega) errAt fixed.errSome (err_write fixed)
      exact .code path (Between.failed (j := 0) fixed exec h done (script ▸ failed)
        (path.direction.trans df))
    · rw [ite_eq_right many] at done
      obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, s13, s15, same⟩ := sizeFits (f := f)
        (fs := fsV) linked room top frame r13 r15 r2 rfl (by omega) (by omega) now at_ stop
      have user : E.data.toNat + E.code.length ≤ 2 ^ 47 := by
        have last := (fixed.read.2 (E.code.length - 1) (by omega)).1
        have v1 : (word (E.code.length - 1)).toNat = E.code.length - 1 := Counts.value (by omega)
        change (E.data + word (E.code.length - 1)).toNat < 2 ^ 47 at last
        rw [BitVec.toNat_add, v1, Nat.mod_eq_of_lt (by omega)] at last
        omega
      have value (n : Nat) (le : n ≤ E.code.length) :
          (E.data + word n).toNat = E.data.toNat + n := by
        have v1 : (word n).toNat = n := Counts.value (by omega)
        rw [BitVec.toNat_add, v1, Nat.mod_eq_of_lt (by omega)]
      have test : (E.data + word next).toNat < E.stop.toNat ↔ next < E.code.length := by
        rw [EvalCall.stop, value _ inside, value _ le_rfl]
        omega
      simp only [test] at pcT
      refine .code path (done t L ⟨pcT, topT, frameT, scriptT.trans script, tlsT,
        path.direction.trans df⟩ s13 s15 ?_)
      have keep : Changes (spots E.sp [(108#64, 4)]) m t.mem := by
        rw [same]
        spot_changes
      have skip (o : Word) (i : Nat) (far : ∀ a ∈ [((108#64 : Word), 4)], SlotsApart a (o, i)) :
          readLE t.mem (E.sp + o) i = readLE m (E.sp + o) i :=
        keep.read (Clear.apart (r := (E.sp + o, i)) fun q mem =>
          spots_apart (zs := [(o, i)])
            (fun a mem z mem' => List.mem_singleton.mp mem' ▸ far a mem) q mem _
            (by simp [spots]))
      refine h.vars fixed exec keep (by decide) (by decide)
        ((skip _ _ (by decide)).trans (cell 88#64 8 (E.during s L).codeStart
          (by simp [EvalCall.cells])))
        ((skip _ _ (by decide)).trans (cell 96#64 4 (E.during s L).depth
          (by simp [EvalCall.cells])))
        ((skip _ _ (by decide)).trans h.stage.count) ?_
        ((skip _ _ (by decide)).trans (cell 112#64 4 (E.during s L).closed
          (by simp [EvalCall.cells]))) rfl rfl rfl rfl
      rw [same, StackReads.four]
      exact Counts.low (by omega)

/-- A handler may load the two pointers and leave the count to the loop. -/
theorem Handled.loaded (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start E mine k u.mem s L) (site : EvalSite fs E (evalEntry + 652) u)
    (r13 : u.regs 13 = L.altOut + word (24 * L.altRows.length)) (r15 : u.regs 15 = L.altOut)
    (next : Handled p H lib post S base start fs E mine k (.ok s)) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have vecAt := h.stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells, EvalCall.during])
  have read : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨pc, q, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, s13, s15, s2, same⟩ := sizeCount (f := f)
    (fs := fsV) linked room top frame vecAt read h.stage.stack.first h.stage.stack.last
    (le_trans h.stage.stack.fits h.stage.stack.small)
  exact .code path (next t L ⟨pcT, topT, frameT, scriptT.trans script, tlsT,
    path.direction.trans df⟩ (s13.trans r13) (s15.trans r15) s2 (same.symm ▸ h))

/-- Most handlers leave the two pointers to the loop too. -/
theorem Handled.going (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start E mine k u.mem s L) (site : EvalSite fs E (evalEntry + 638) u)
    (next : Handled p H lib post S base start fs E mine k (.ok s)) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have cell (o : Word) (w : Word) (mem : (o, 8, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) 8 = w := h.stage.cells _ mem
  have vecAt := cell 160#64 E.vec (by simp [EvalCall.cells, EvalCall.during])
  have first := cell 320#64 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have last := cell 328#64 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have read : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨pc, q, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, r13, r15, r2, same⟩ := sizeLoad (f := f)
    (fs := fsV) linked room top frame vecAt read h.stage.stack.first h.stage.stack.last
    (le_trans h.stage.stack.fits h.stage.stack.small) first last
  exact .code path (next t L ⟨pcT, topT, frameT, scriptT.trans script, tlsT,
    path.direction.trans df⟩ r13 r15 r2 (same.symm ▸ h))

end BtcLean.Impl.ISA.X86.Interpreter
