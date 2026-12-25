import BtcLean.Impl.ISA.X86.InterpreterCatchCode
import BtcLean.Impl.ISA.X86.InterpreterFailing
import BtcLean.Impl.ISA.X86.ThrowNumber

/-!
  # EvalScript catches the error on x86-64

  Checked claims:
  * `Stage.caught`: the catch block of EvalScript sets the status 1 and goes
    to the common exit with a valid state.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop}

/-- A call that keeps the blocks keeps the state. -/
theorem Stage.quiet (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (q : H.Quiet (spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    Stage H S base start E mine k heap n old room last out cap rows temp :=
  h.step fixed q.keeps gap fit (h.work.quiet q (fixed.frame.slots fit))

/-- The catch block leads to the common exit. -/
theorem Stage.caught (h : Throwing p H F lib S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (stage : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (site : EvalSite fs E (evalEntry + 23547) u) (raised : F.raised u.mem (u.regs 0))
    (done : Failing p H lib post S base start fs E mine k 1) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, frame, script, rfl, df⟩ := site
  dsimp only at *
  obtain ⟨-, t, path, ⟨m1, call1⟩, rdi1, keep1, bp1, twelve1⟩ := catchEnter (f := f)
    (fixed.linked.work fixed.ses stage.work) (h.linked.work fixed.ses stage.work) room' top
  have own1 := fixed.frame.owned stage.work (os := [(18446744073709551608#64, 8)]) (by decide)
  have stage1 := stage.changes fixed keep1 (by decide) (by decide)
  refine .code path (beginCatch h.cover fixed.ses fixed.frame (by decide) (by decide) call1
    (path.direction.trans df) (by decide) (rdi1 ▸ F.raised_changes raised keep1 own1)
    fun v site2 quiet2 caught2 => ?_)
  rw [throwRange_number .begin rfl] at quiet2
  have stage2 := stage1.quiet fixed quiet2 (by decide) (by decide)
  have kept2 := calleeSaved_all.mp site2.kept
  obtain ⟨pc2, r2, f2, m2, fs2⟩ := v
  obtain ⟨pcE, top2, -, tls2, df2⟩ := site2
  dsimp only at *
  subst pcE tls2
  obtain ⟨-, t, path, m3, keep3, status3, call3, bp3, twelve3⟩ := catchStatus (f := f2) (fs := fs2)
    (h.linked.work fixed.ses stage2.work) room' top2 (kept2.2.1.trans (bp1.trans frame))
    (stage2.cells (152#64, 8, E.err) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
  have own3 : ∀ r ∈ [(E.err, 4)], H.Owned m2 r.1 r.2 := List.forall_mem_singleton.mpr
    (stage2.work.owned (r := (E.err, 4)) ⟨S, List.mem_cons_self, fixed.errInside⟩)
  have stage3 := stage2.status fixed keep3
  have link : Changes (spots E.sp [(18446744073709551608#64, 8)]) m3 t.mem := by
    rw [call3.mem, linkSlot_eq]
    exact storeLE_changes
  have own4 := fixed.frame.owned stage3.work (os := [(18446744073709551608#64, 8)]) (by decide)
  have stage4 := stage3.changes fixed link (by decide) (by decide)
  refine .code path (endCatch h.cover fixed.ses fixed.frame (by decide) (by decide) call3
    (path.direction.trans df2) (by decide)
    (F.caught_changes (F.caught_changes caught2 keep3 own3) link own4) fun v site5 quiet5 => ?_)
  rw [throwRange_number .finish rfl] at quiet5
  have stage5 := stage4.quiet fixed quiet5 (by decide) (by decide)
  have away {o : Word} {i : Nat} (fit : (o + 65760#64).toNat + i ≤ 67616) :
      Clear [(E.sp + o, i)] E.err 4 := Clear.apart (r := (E.err, 4))
    (List.forall_mem_singleton.mpr (fixed.errApart.mono (E.slot o i fit)))
  have status5 : readLE v.mem E.err 4 = 1 :=
    (quiet5.keeps.read (stage4.work.owned (r := (E.err, 4))
      ⟨S, List.mem_cons_self, fixed.errInside⟩) (away (by decide))).trans
        ((link.read (away (by decide))).trans status3)
  have kept5 := calleeSaved_all.mp site5.kept
  obtain ⟨pc5, r5, f5, m5, fs5⟩ := v
  obtain ⟨pcE, top5, -, tls5, df5⟩ := site5
  dsimp only at *
  subst pcE tls5
  have frame5 := kept5.2.1.trans (bp3.trans (kept2.2.1.trans (bp1.trans frame)))
  obtain ⟨-, t, path, pc, tls, mem, top6, bp6, twelve6, r13, r15, r14⟩ := catchLeave (f := f5)
    (fs := fs5) (h.linked.work fixed.ses stage5.work) room' top5 frame5
    (stage5.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (stage5.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells]))
  exact .code path (done t _ _ _ _ _ _ _ ⟨pc, top6, bp6.trans frame5, twelve6.trans
    (kept5.2.2.1.trans (twelve3.trans (kept2.2.2.1.trans (twelve1.trans script)))), tls,
    path.direction.trans df5⟩ r13 r15 r14 (mem ▸ status5) (mem ▸ stage5))

end BtcLean.Impl.ISA.X86.Interpreter
