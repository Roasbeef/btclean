import BtcLean.Impl.ISA.RV64.Chain.BtcdPeriodMiss

/-!
  # The loop of btcd that goes back over the periods on RV64

  The loop collects the last blocks of the periods until it finds a known state.

  Checked claims:
  * `leads_periodCollect`: the loop ends at a block whose state is in the map, or it has passed
    all periods.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o g g' : Word} {j k rest : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r : Nat → Word} {m : Memory}

/-- The loop has ended. The map has room for the states of the periods in the slice, and `rest`
of the heap is left. -/
def PeriodsKnown (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (size : Nat)
    (r : Nat → Word) (m : Memory) (rest : Nat) (s : State) : Prop :=
  ∃ j ms c k, j ≤ J.count ∧ c.keys.card + j ≤ size ∧ rest ≤ k ∧ PeriodStop G S W J j ms c r m k s

/-- The loop passes the periods with unknown states. -/
theorem leads_periodCollect (libs : PeriodLibs G S V W t o g g') (facts : PeriodFacts G S V J r)
    (le : j ≤ J.count) (enough : (J.count - j) * (16 * G.fee + 176 + 32 * J.count) +
      W.total c.keys.card + rest ≤ k) {s : State} (head : PeriodHead G S W J j ms c r m k s) :
    Leads G.p G.lib s (PeriodsKnown G S W J (c.keys.card + J.count) r m rest) := by
  induction left : J.count - j generalizing j k s with
  | zero =>
    refine (leads_periodLook libs facts le head).mono fun s next => ?_
    rcases next with stop | miss
    · exact ⟨j, ms, c, k, le, by omega, by omega, stop⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, lt, -⟩ := miss
      omega
  | succ n ih =>
    refine (leads_periodLook libs facts le head).bind fun s next => ?_
    rcases next with stop | miss
    · exact .done ⟨j, ms, c, k, le, by omega, by omega, stop⟩
    · rw [left, Nat.succ_mul] at enough
      refine (leads_periodMiss libs facts (by omega) miss).bind fun s next => ?_
      rcases next with ⟨ms', c', k', card, cost, stop⟩ | head
      · exact .done ⟨j, ms', c', k', le, by omega, by omega, stop⟩
      · refine ih (by omega) ?_ head (by omega)
        rw [show J.count - (j + 1) = n by omega]
        omega

end BtcLean.Impl.ISA.RV64.Chain
