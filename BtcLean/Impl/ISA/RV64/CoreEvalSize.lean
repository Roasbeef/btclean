import BtcLean.Impl.ISA.RV64.CoreEvalFailing
import BtcLean.Impl.ISA.RV64.CoreEvalFrame
import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode

/-!
  # The end of one step on RV64

  Every handler that succeeds arrives at the check of the stack size. After
  the check the loop counts the position and looks for more bytes.

  Checked claims:
  * `Between.failed`: a stored status and the jump to the exit agree with an
    error of the reference.
  * `Stepped.handled`: the end of the step has the result of the reference.
  * `Handled.going`: a handler may also stop at the code that counts the
    elements.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState ScriptError)
open BtcLean.Script.Interpreter (checkStackSize)
open CoreSpend

/-- What follows one step that has the result of the reference. After success
the machine is at the top of the loop if there are bytes left, and at the
final check of the conditionals otherwise. The position is `next`. -/
def Stepped (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine : List (Word × Nat)) (k next : Nat) : Except ScriptError ExecState → Prop
  | .ok s => ∀ v L,
      EvalSite (E.during s L) (if next < E.code.length then evalEntry + 372 else evalEntry + 516)
        v →
      v.regs 25 = L.altOut + word (24 * L.altRows.length) → v.regs 26 = L.altOut →
      Between H S base start E mine k v.mem s L → Served p lib post v
  | .error e => Handled p H lib post S base start E mine k (.error e)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell : Word} {E : EvalCall} {mine : List (Word × Nat)} {k j next : Nat}
  {s : ExecState} {L : Layout} {u t : State} {post : State → Prop} {e : ScriptError}
  {r : Except ScriptError ExecState} {g : Nat → Word}

/-- Stores to the status word keep the state. -/
theorem Between.status (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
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
    alt := h.alt.keeps keeps (h.stage.work.owned (r := (E.sp + 336#64, 24))
        ⟨S, List.mem_cons_self, fixed.frame.slot 336#64 24 (by decide)⟩)
      (fun b mem => Heap.block_owned (h.stage.work.live b (side mem)))
      (List.forall_mem_singleton.mpr (fixed.errApart.mono (E.slot 336#64 24 (by decide))).symm)
      (List.forall_mem_singleton.mpr fun b mem =>
        ((h.stage.work.away b (side mem)).mono_right fixed.errInside).symm)
    trail := ⟨news, trail.next keeps (List.forall_mem_singleton.mpr
      ⟨(E.err, 4), by simp [EvalCall.ranges], .refl⟩), listed⟩
    held := exec.held h.stage.work keeps (List.forall_mem_singleton.mpr (.inr (.inr (.inl rfl))))
      h.held }

/-- The register part of a failure leads to the exit. -/
theorem Between.failed (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (h : Between H S base start E mine (k + j) m s L)
    (next : Handled p H lib post S base start E mine k (.error e))
    (hold : EvalHold (E.during s L) g)
    (failed : FailedAt g (L.altOut + word (24 * L.altRows.length)) L.altOut
      (storeLE 4 m E.err (word (Spend.statusCode e).toNat)) t) : Served p lib post t := by
  obtain ⟨pc, regs, r25, r26, r8, same⟩ := failed
  refine next t g s L hold ⟨.inl pc, regs, r25, r26, r8⟩ ?_
    (same.symm ▸ h.fewer.status fixed exec storeLE_changes)
  rw [same, X86.StackReads.four]
  exact X86.Counts.low (BitVec.isLt _)

/-- The size check leads to the next step. -/
theorem Stepped.handled (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (cursor : E.cursor = E.data + word next) (inside : next ≤ E.code.length)
    (early : ∀ s, r = .ok s → s.opcodePosition < next)
    (done : Stepped p H lib post S base start E mine k next (r.bind checkStackSize)) :
    Handled p H lib post S base start E mine k r := by
  cases r with
  | error e => exact done
  | ok s =>
    intro v L site r25 r26 r20 r12 h
    have position := early s rfl
    have linked := fixed.linked.work fixed.ses h.stage.work
    have room := fixed.frame.room fixed.ses
    have small := fixed.fits
    have bound := fixed.ses.ends fixed.read
    have write : DataAccess p.writable E.err 4 := err_write fixed
    have mainFits := h.stage.stack.fits
    have mainSmall := h.stage.stack.small
    have altFits := h.alt.fits
    have altSmall := h.alt.small
    have at_ := (h.stage.cells (208#64, 8, E.cursor)
      (by simp [EvalCall.cells, EvalCall.during])).trans cursor
    have total : s.stack.length + s.altStack.length = L.rows.length + L.altRows.length := by
      rw [← h.items, ← h.altItems, stackItems_length, stackItems_length]
    change Stepped p H lib post S base start E mine k next (checkStackSize s) at done
    unfold checkStackSize at done
    have regs := site.hold.all
    obtain ⟨pc, q, m⟩ := v
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    by_cases many : 1000 < s.stack.length + s.altStack.length
    · rw [ite_eq_left many] at done
      obtain ⟨t, path, failed⟩ := sizeOver linked r25 rfl r26 r12 r20 (by omega)
        (by omega) (by omega) regs.2.2.2.2.2.1 fixed.errSome write
      exact .code path (Between.failed (j := 0) fixed exec h done hold failed)
    · rw [ite_eq_right many] at done
      obtain ⟨t, path, pcT, kept, s23, s25, s26, same⟩ := sizeFits linked room regs.1 r25 r26 r12
        r20 (by omega) regs.2.2.2.2.2.2.2.2.1
        (by change s.opcodePosition < _; omega) at_ regs.2.2.2.2.2.2.2.2.2.2
      have value (n : Nat) (le : n ≤ E.code.length) :
          (E.data + word n).toNat = E.data.toNat + n := by
        have v1 : (word n).toNat = n := X86.Counts.value (by omega)
        rw [BitVec.toNat_add, v1, Nat.mod_eq_of_lt (by omega)]
      have test : (E.data + word next).toNat < (E.during s L).stop.toNat ↔
          next < E.code.length := by
        change _ < (E.data + word E.code.length).toNat ↔ _
        rw [value _ inside, value _ le_rfl]
        omega
      simp only [test] at pcT
      refine .code path (done t L ⟨pcT, ?_⟩ s25 s26 ?_)
      · obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, -, r24, r27⟩ := regs
        simp only [EvalHold, EvalCall.live, List.forall_mem_cons, List.not_mem_nil,
          false_imp_iff, implies_true, and_true]
        exact ⟨(kept 2 (by decide) (by decide)).trans r2, (kept 3 (by decide) (by decide)).trans r3,
          (kept 4 (by decide) (by decide)).trans r4, (kept 9 (by decide) (by decide)).trans r9,
          (kept 18 (by decide) (by decide)).trans r18, (kept 19 (by decide) (by decide)).trans r19,
          (kept 21 (by decide) (by decide)).trans r21, (kept 22 (by decide) (by decide)).trans r22,
          s23, (kept 24 (by decide) (by decide)).trans r24,
          (kept 27 (by decide) (by decide)).trans r27⟩
      · rw [same]
        have still := h.stage
        exact { h with
          stage := { still with cells := still.cells }
          held := fun tap => (h.held tap).move (fun _ _ => rfl) rfl rfl }

/-- A handler may leave the count of the elements to the loop. -/
theorem Handled.going (fixed : EvalFixed p H lib S base start cell E)
    (h : Between H S base start E mine k u.mem s L)
    (site : EvalSite (E.during s L) (evalEntry + 460) u)
    (next : Handled p H lib post S base start E mine k (.ok s)) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.stage.work
  have cell (o : Word) (w : Word) (mem : (o, 8, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) 8 = w := h.stage.cells _ mem
  have first := cell 336#64 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have last := cell 344#64 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have regs := site.hold.all
  have ratio := fixed.third.now h.stage.work
  obtain ⟨pc, q, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, pcT, kept, r25, r26, r12, r20, same⟩ :=
    countStack linked (fixed.frame.room fixed.ses) regs.1 regs.2.2.2.1 read fixed.vecEven
      h.stage.stack.first h.stage.stack.last (le_trans h.stage.stack.fits h.stage.stack.small)
      first last ratio fixed.third.read
  exact .code path (next t L ⟨pcT, hold.keep kept⟩ r25 r26 r20 r12 (same.symm ▸ h))

end BtcLean.Impl.ISA.RV64.CoreEval
