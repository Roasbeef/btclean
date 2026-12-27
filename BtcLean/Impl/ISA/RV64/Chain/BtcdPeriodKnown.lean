import BtcLean.Impl.ISA.RV64.Chain.BtcdPeriodCollect

/-!
  # The first known state in btcd's loop over the periods on RV64

  The function reads the state at the end of the loop that goes back from its map. If there is
  no block, then the state is `defined`. The slice then has the blocks for the loop that goes
  forward again.

  Checked claims:
  * `leads_periodKnown`: the loop that goes forward starts with the right state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o g g' e v u : Word} {cap j k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r q : Nat → Word} {m heap : Memory}

/-- The head of the loop that goes forward. The slice has the last blocks of `j` periods, and
the function knows the state of the period `n`. -/
def PeriodForward (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (j n : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (k : Nat) (s : State) : Prop :=
  s.pc = 0x2ecd4e#64 ∧ ∃ e cap, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧
    s.regs 5 = BitVec.ofNat 64 (stateCode (periodState J.F J.period J.threshold J.chain n)) ∧
    s.regs 6 = BitVec.ofNat 64 n + 18446744073709551615#64 ∧ s.regs 9 = e ∧
    s.regs 10 = BitVec.ofNat 64 J.period ∧
    readLE s.mem (r 2 + 18446744073709551544#64) 8 = e

set_option maxRecDepth 65536 in
/-- The function reads the state of the period from its map. -/
theorem leads_periodKnown (libs : PeriodLibs G S V W t o g g') (facts : PeriodFacts G S V J r)
    (le : j ≤ J.count) {s : State} (stop : PeriodStop G S W J j ms c r m k s) :
    Leads G.p G.lib s (PeriodForward G S W J j j ms c r m k) := by
  obtain ⟨pc, q, heap⟩ := s
  obtain ⟨pc_eq, e, cap, run, at5, at7, at9, at10, len, place, present⟩ := stop
  dsimp only at pc_eq run at5 at7 at9 at10 len place present
  subst pc_eq
  have run' := run
  period_open facts libs run
  rcases Nat.eq_or_lt_of_le le with last | lt
  · have none : back S J.a (j * J.period) = 0#64 := last ▸ facts.none
    go_run
    rw [ite_eq_left none]
    go_run 734
    refine .done ⟨rfl, e, cap, run'.scratch libs facts (by dsimp only; region)
      ⟨jumps, votes, header, index, work, time⟩ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only
    case refine_3 =>
      rw [last, periodState_end facts.len]
      simp only [↓readPut]
      rfl
    all_goals period_side
  · obtain ⟨x, y, l, block⟩ := facts.block lt
    have hash := block.chain.1.hash
    have some := block.chain.1.some
    have key : Shown G.p.readable 1 (back S J.a (j * J.period) + 16#64, 32) := by
      simpa only [x.hash.2] using hash.shown
    have key' : Within S.I (back S J.a (j * J.period) + 16#64, 32) := by
      simpa only [x.hash.2] using hash.own
    replace present := present x y l block
    go_run
    rw [ite_eq_right some]
    go_run
    refine leads_recall libs.states now pool (c := c) (b := hashKey x.hash) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_1 =>
      simp only [↓readPut]
      refine libs.states.same map
        (pool.same (w := [(r 2 + 18446744073709551416#64, 152)]) ?_ ?_) <;> region
    case refine_13 =>
      simp only [↓readPut]
      refine hashKey_at ((hash.bytes still).same x.hash.2 ?_)
      region
    case refine_14 =>
      go_next q₁ heap₁ ⟨pool, bytes, map, elem, found, value⟩
      rw [present] at found
      obtain ⟨s, at_⟩ := Option.isSome_iff_exists.mp present
      have right := (valid x.hash s at_).2.trans block.code
      replace value := value s at_
      go_run 734
      refine .done ⟨rfl, e, cap, run'.next now pool ?_
          (fun s mem => (fresh s mem).last (pool.held s mem)) valid
          ⟨jumps, votes, header, index, work, time⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
      case refine_10 => simp only [↓readPut, right]
      all_goals try dsimp only
      all_goals period_side
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
