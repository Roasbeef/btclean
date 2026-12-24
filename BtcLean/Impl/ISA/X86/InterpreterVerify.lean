import BtcLean.Impl.ISA.X86.InterpreterAnswer
import BtcLean.Impl.ISA.X86.InterpreterPopCode

/-!
  # The end of EQUALVERIFY on x86-64

  Checked claims:
  * `verifyPop`: a true answer is removed, and the opcode reaches the size
    check.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow} {u : State}
  {post : State → Prop}

/-- The count of the elements reaches the size check. -/
private theorem verifyDone (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (site : EvalSite fs E (evalEntry + 12725) u) (at_ : u.regs 3 = E.vec)
    (next : Checking p H lib post S base start fs E mine k n (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have alt : readLE u.mem (E.sp + 320#64) 8 = 0 :=
    h.cells (320#64, 8, 0) (by simp [EvalCall.cells])
  have altEnd : readLE u.mem (E.sp + 328#64) 8 = 0 :=
    h.cells (328#64, 8, 0) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, r13, r15, r2, same⟩ :=
    verifyCounted (f := f) (fs := fsV) linked room' top frame at_ readVec h.stack.first
      h.stack.last (le_trans h.stack.fits h.stack.small) alt altEnd
  exact .code path (next t old room last out cap rows ⟨pcT, topT, frameT.trans frame,
    scriptT.trans script, tlsT, path.direction.trans df⟩ r13 r15 r2 rfl (by rwa [same]))

/-- EQUALVERIFY removes a true answer. -/
theorem verifyPop (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 12710) u)
    (next : Checking p H lib post S base start fs E mine k n (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, call, arg⟩ := verifyCall (f := f) (fs := fsV) linked room' top frame vecAt
  have stage := h.changes fixed (link_changes call) (by decide) (by decide)
  have linkedW := fixed.linked.work fixed.ses stage.work
  obtain ⟨header, end_, few, source, away, short⟩ := stage.top fixed
  have linkAt := call.link
  rw [call.top, linkSlot_eq] at linkAt
  refine .code path (stage.popped (os := popSlots) (g := put r 3 E.vec)
    (back := evalEntry + 12725) (x := readLE w.mem (E.sp + 180#64) 4)
    (Q := fun t => t.pc = evalEntry + 12725 ∧ t.fsBase = fsV ∧ t.regs 4 = E.sp ∧
      ∀ j ∈ calleeSaved, t.regs j = put r 3 E.vec j) fixed
    (path.direction.trans df) (by decide) rfl (by decide) (by decide) (by decide) ?_ ?_ ?_)
  · obtain ⟨pcW, rW, fW, mW, fsW⟩ := w
    obtain ⟨pcE, tls, mem, topW, kept⟩ := call
    dsimp only at *
    subst pcE tls
    rw [linkSlot_eq] at topW
    have := popBody (f := fW) (fs := fsW) (back := evalEntry + 12725) (guard := E.guard) linkedW
      room' topW arg (by decide) linkAt
      ((fixed.ses.canary stage.work).trans fixed.guard) fixed.ses.tls
      (fixed.frame.guard fixed.ses) readVec writeVec fixed.apart away
      (fixed.ses.away.mono fixed.inside).reads stage.stack.first end_ rfl few source
      (stage.topVec fixed) header.first header.stop
    obtain ⟨user, t, pathT, keep, ended, tlsT, keptT, rest⟩ := this
    refine ⟨user, t, pathT, t.mem, keep, ended, ?_⟩
    have keptT' (j : Nat) (mem : j ∈ calleeSaved) := (keptT j mem).trans (kept j mem)
    by_cases none : row.ptr = 0
    · rw [ite_eq_left none] at rest ⊢
      exact ⟨⟨rest.1, tlsT, rest.2, keptT'⟩, rfl⟩
    · rw [ite_eq_right none] at rest ⊢
      have linkT := (keep.read (Clear.apart (r := (E.sp + 18446744073709551608#64, 8))
        (List.forall_mem_cons.mpr ⟨((fixed.apart.mono (E.slot 18446744073709551608#64 8
          (by decide))).mono_right (vecEnd E)).symm, List.forall_mem_singleton.mpr
            (SlotsApart.spots (r := (18446744073709551576#64, 32))
              (s := (18446744073709551608#64, 8)) (by decide))⟩))).trans linkAt
      rw [← linkSlot_eq] at linkT
      exact ⟨⟨rest.1, tlsT, (same_store linkT).symm, rest.2.1.trans (linkSlot_eq _).symm, keptT'⟩,
        rest.2.2⟩
  · intro t dfT done _ stageT
    obtain ⟨pcT, tlsT, topT, keptT⟩ := done
    rw [calleeSaved_all] at keptT
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptT
    exact verifyDone fixed stageT ⟨pcT, topT, keptT.2.1.trans frame, keptT.2.2.1.trans script,
      tlsT, dfT⟩ keptT.1 next
  · intro v siteV _ stageV
    have keptV := siteV.kept
    rw [calleeSaved_all] at keptV
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
    exact verifyDone fixed stageV ⟨siteV.pc, siteV.top, keptV.2.1.trans frame,
      keptV.2.2.1.trans script, siteV.tls, siteV.direction⟩ keptV.1 next

end BtcLean.Impl.ISA.X86.Interpreter
