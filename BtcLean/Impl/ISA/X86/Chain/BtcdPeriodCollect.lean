import BtcLean.Impl.ISA.X86.Chain.BtcdPeriodLook
import BtcLean.Impl.ISA.X86.Chain.BtcdPeriodMiss

/-!
  # The loop of btcd that goes back over the periods on x86-64

  The loop collects the last blocks of the periods until it finds a known state.

  Checked claims:
  * `leads_periodCollect`: the loop ends at a block whose state is in the map, or it has passed
    all periods.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView StateView)
open BtcLean.Impl.ISA.RV64.Chain (PeriodSite)
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o j' fs : Word} {j k rest : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r : Nat → Word} {m : Memory}

/-- The loop passes the periods with unknown states. -/
theorem leads_periodCollect (libs : PeriodLibs G S V W t o j') (facts : PeriodFacts G S V J r m)
    (le : j ≤ J.count) (enough : (J.count - j) * (16 * G.fee + 176 + 32 * J.count) +
      W.total c.keys.card + rest ≤ k) {s : State} (head : PeriodHead G S W J j ms c r m fs k s) :
    Leads G.p G.lib s (PeriodsKnown G S W J (c.keys.card + J.count) r m fs rest) := by
  induction left : J.count - j generalizing j k s with
  | zero =>
    refine (leads_periodLook libs facts le head).mono fun s next => ?_
    rcases next with stop | forward | miss
    · exact ⟨j, ms, c, k, le, by omega, by omega, .inl stop⟩
    · exact ⟨j, ms, c, k, le, by omega, by omega, .inr forward⟩
    · obtain ⟨-, -, -, -, -, -, lt, -⟩ := miss
      omega
  | succ n ih =>
    refine (leads_periodLook libs facts le head).bind fun s next => ?_
    rcases next with stop | forward | miss
    · exact .done ⟨j, ms, c, k, le, by omega, by omega, .inl stop⟩
    · exact .done ⟨j, ms, c, k, le, by omega, by omega, .inr forward⟩
    · rw [left, Nat.succ_mul] at enough
      refine (leads_periodMiss libs facts (by omega) miss).bind fun s next => ?_
      rcases next with ⟨ms', c', k', card, cost, stop⟩ | head
      · exact .done ⟨j, ms', c', k', le, by omega, by omega, .inl stop⟩
      · refine ih (by omega) ?_ head (by omega)
        rw [show J.count - (j + 1) = n by omega]
        omega

end BtcLean.Impl.ISA.X86.Chain
