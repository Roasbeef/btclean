import BtcLean.Impl.ISA.RV64.Chain.BtcdPeriodAdvance

/-!
  # The loop of btcd that goes forward over the periods on RV64

  The loop computes the states of the periods in the slice, from the first period to the last.

  Checked claims:
  * `leads_periodFinish`: the loop ends behind the last period.
  * `leads_periodCompute`: the function returns the state of the last period. Its map has only
    right states.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o g g' : Word} {j n k size : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r : Nat → Word} {m : Memory}

/-- The function has returned the number `s` of a state. Its map has right states for at most
`size` blocks, and nobody has the lock of the index. -/
def PeriodsReturned (G : Program) (W : StateView) (J : PeriodSite) (size s : Nat)
    (r : Nat → Word) (m : Memory) : State → Prop :=
  Returned G ⟨0x2eca70#64, r, m⟩ ((r 2 + 8#64, 40) :: (J.i + 40#64, 4) :: J.old) J.cost
    fun q heap => q 10 = BitVec.ofNat 64 s ∧ q 11 = 0#64 ∧ readLE heap (J.i + 40#64) 4 = 0#64 ∧
      ∃ ms c, W.holds heap J.p ms c ∧ c.keys.card ≤ size ∧ (∀ s ∈ ms, Fresh G m heap J.old s) ∧
        ∀ b s, c.lookup b = some s → ∃ H, b = hashKey H ∧ J.T H ≠ [] ∧ s = J.code H

set_option maxRecDepth 65536 in
/-- The loop is over. -/
theorem leads_periodFinish (libs : PeriodLibs G S V W t o g g') (facts : PeriodFacts G S V J r)
    (card : c.keys.card ≤ size) {s : State} (head : PeriodForward G S W J j 0 ms c r m k s) :
    Leads G.p G.lib s (PeriodsReturned G W J size
      (stateCode (periodState J.F J.period J.threshold J.chain 0)) r m) := by
  obtain ⟨pc, q, heap⟩ := s
  obtain ⟨pc_eq, e, cap, run, at5, at6, at9, at10, place⟩ := head
  dsimp only at pc_eq run at5 at6 at9 at10 place
  subst pc_eq
  period_open facts libs run
  have shown' := frame.toShown
  go_run
  delta PeriodsReturned
  go_return
  exact ⟨trivial, trivial, free, ms, c, map, card, fresh, valid⟩

/-- The loop computes the states of the periods in the slice. -/
theorem leads_periodCompute (libs : PeriodLibs G S V W t o g g') (facts : PeriodFacts G S V J r)
    (le : j ≤ J.count) (lt : n ≤ j) (card : c.keys.card + n ≤ size)
    (enough : n * (36 * G.fee + 352 + W.total size) ≤ k) {s : State}
    (head : PeriodForward G S W J j n ms c r m k s) :
    Leads G.p G.lib s (PeriodsReturned G W J size
      (stateCode (periodState J.F J.period J.threshold J.chain 0)) r m) := by
  induction n generalizing ms c k s with
  | zero => exact leads_periodFinish libs facts card head
  | succ n ih =>
    have more : W.total c.keys.card ≤ W.total size := libs.states.mono (by omega)
    rw [Nat.succ_mul] at enough
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + W.total c.keys.card + (36 * G.fee + 352) :=
      ⟨k - W.total c.keys.card - (36 * G.fee + 352), by omega⟩
    refine (leads_periodJudge libs facts le (by omega) head).bind fun s judged => ?_
    refine (leads_periodAdvance libs facts le (by omega) judged).bind fun s next => ?_
    obtain ⟨ms', c', card', next⟩ := next
    exact ih (by omega) (by omega) (by omega) next

end BtcLean.Impl.ISA.RV64.Chain
