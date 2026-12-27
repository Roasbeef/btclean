import BtcLean.Impl.ISA.RV64.CoreEvalCatchCode
import BtcLean.Impl.ISA.RV64.CoreEvalFailing
import BtcLean.Impl.ISA.RV64.CoreThrowCall
import BtcLean.Impl.ISA.RV64.CoreThrowRaise

/-!
  # EvalScript catches the error on RV64

  Checked claims:
  * `Stage.caught`: the catch block of EvalScript sets the status 1 and goes
    to the common exit with a valid state.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop}

/-- A call that keeps the blocks keeps the state. -/
theorem Stage.quiet (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start cell E) (q : H.Quiet (spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520) :
    Stage H S base start E mine k heap n old room last out cap rows temp :=
  h.step fixed q.keeps gap fit (h.work.quiet q (fixed.frame.slots fit))

/-- The catch block leads to the common exit. -/
theorem Stage.caught (h : lib.Covers (throwLibrary H F))
    (fixed : EvalFixed p H lib S base start cell E)
    (stage : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (pc : u.pc = evalEntry + 16880) (hold : EvalHold E u.regs)
    (raised : F.raised u.mem (u.regs 10)) (done : Failing p H lib post S base start E mine k 1) :
    Served p lib post u := by
  have spot (s : ThrowService) (short : s.depth = 4096) :
      [throwRange s E.sp] = spots E.sp [(18446744073709547520#64, 4096)] := by
    rw [throwRange_number s short]
    rfl
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pc1, link1, rfl, arg1, kept1⟩ := catchEnter (r := r)
    (fixed.linked.work fixed.ses stage.work)
  have hold1 := hold.keep kept1
  refine .code path (beginCatch h fixed.ses fixed.frame (by decide) (by decide)
    ⟨pc1, rfl, link1, hold1.all.1, fun _ _ => rfl⟩ (by decide) (arg1 ▸ raised)
    fun v site2 quiet2 caught2 => ?_)
  rw [spot .begin rfl] at quiet2
  have stage2 := stage.quiet fixed quiet2 (by decide) (by decide)
  have hold2 := hold1.back site2
  obtain ⟨pc2, r2, m2⟩ := v
  obtain ⟨pcE, -, -⟩ := site2
  dsimp only at *
  subst pcE
  obtain ⟨t, path, pc3, link3, keep3, status3, kept3⟩ := catchStatus
    (fixed.linked.work fixed.ses stage2.work) hold2.all.2.2.2.2.2.1 fixed.errSome (err_write fixed)
  have own3 : ∀ r ∈ [(E.err, 4)], H.Owned m2 r.1 r.2 := List.forall_mem_singleton.mpr
    (stage2.work.owned (r := (E.err, 4)) ⟨S, List.mem_cons_self, fixed.errInside⟩)
  have stage3 := stage2.status fixed keep3
  have hold3 := hold2.keep kept3
  refine .code path (endCatch h fixed.ses fixed.frame (by decide) (by decide)
    ⟨pc3, rfl, link3, hold3.all.1, fun _ _ => rfl⟩ (by decide)
    (F.caught_changes caught2 keep3 own3) fun v site5 quiet5 => ?_)
  rw [spot .finish rfl] at quiet5
  have stage5 := stage3.quiet fixed quiet5 (by decide) (by decide)
  have hold5 := hold3.back site5
  have status5 : readLE v.mem E.err 4 = 1 :=
    (quiet5.keeps.read (stage3.work.owned (r := (E.err, 4))
      ⟨S, List.mem_cons_self, fixed.errInside⟩) (Clear.apart (r := (E.err, 4))
        (List.forall_mem_singleton.mpr (fixed.errApart.mono
          (E.slot 18446744073709547520#64 4096 (by decide)))))).trans status3
  obtain ⟨pc5, r5, m5⟩ := v
  obtain ⟨pcE, -, -⟩ := site5
  dsimp only at *
  subst pcE
  obtain ⟨t, path, failed⟩ := catchLeave (fixed.linked.work fixed.ses stage5.work)
    (fixed.frame.room fixed.ses) hold5.all.1
    (stage5.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (stage5.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells]))
  have same : t.mem = m5 := failed.2.2.2.2.2
  exact .code path (done t r5 _ _ _ _ _ _ _ hold5 (by rwa [same]) (same ▸ status5) (same ▸ stage5))

end BtcLean.Impl.ISA.RV64.CoreEval
