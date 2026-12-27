import BtcLean.Impl.ISA.X86.Chain.BtcdPeriodAdvance

/-!
  # The loop of btcd that goes forward over the periods on x86-64

  The loop computes the states of the periods in the slice, from the first period to the last.

  Checked claims:
  * `leads_periodFinish`: the loop ends behind the last period.
  * `leads_periodCompute`: the function returns the state of the last period. Its map has only
    right states.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView StateView)
open BtcLean.Impl.ISA.RV64.Chain (PeriodSite)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o j' fs : Word} {j n k size : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r : Nat → Word} {m : Memory} {g : Flags}

set_option maxRecDepth 65536 in
/-- The loop is over. -/
theorem leads_periodFinish (libs : PeriodLibs G S V W t o j') (facts : PeriodFacts G S V J r m)
    (card : c.keys.card ≤ size) {s : State} (head : PeriodForward G S W J j 0 ms c r m fs k s) :
    Leads G.p G.lib s (PeriodsReturned G W J size
      (stateCode (periodState J.F J.period J.threshold J.chain 0)) r m g fs) := by
  obtain ⟨pc, q, flags, heap, seg⟩ := s
  obtain ⟨pc_eq, seg_eq, e, cap, run, at0, at2, at3, at7, place⟩ := head
  dsimp only at pc_eq seg_eq run at0 at2 at3 at7 place
  subst pc_eq seg_eq
  xperiod_open facts libs run
  have down : q 2 = 18446744073709551615#64 := by
    rw [at2]
    rfl
  obtain ⟨zero₁, zero₂⟩ := facts.zero
  xgo_run
  delta PeriodsReturned
  xgo_return
  exact ⟨trivial, trivial, free, ms, c, map, card, fresh, valid⟩

/-- The loop computes the states of the periods in the slice. -/
theorem leads_periodCompute (libs : PeriodLibs G S V W t o j') (facts : PeriodFacts G S V J r m)
    (step : ThresholdStep G V J.T J.f J.n J.F J.i J.period J.threshold J.chain)
    (le : j ≤ J.count) (lt : n ≤ j) (card : c.keys.card + n ≤ size)
    (enough : n * (36 * G.fee + 352 + W.total size) ≤ k) {s : State}
    (head : PeriodForward G S W J j n ms c r m fs k s) :
    Leads G.p G.lib s (PeriodsReturned G W J size
      (stateCode (periodState J.F J.period J.threshold J.chain 0)) r m g fs) := by
  induction n generalizing ms c k s with
  | zero => exact leads_periodFinish libs facts card head
  | succ n ih =>
    have more : W.total c.keys.card ≤ W.total size := libs.states.mono (by omega)
    rw [Nat.succ_mul] at enough
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + W.total c.keys.card + (36 * G.fee + 352) :=
      ⟨k - W.total c.keys.card - (36 * G.fee + 352), by omega⟩
    refine (leads_periodJudge libs facts step le (by omega) head).bind fun s judged => ?_
    refine (leads_periodAdvance libs facts le (by omega) judged).bind fun s next => ?_
    obtain ⟨ms', c', card', next⟩ := next
    exact ih (by omega) (by omega) (by omega) next

end BtcLean.Impl.ISA.X86.Chain
