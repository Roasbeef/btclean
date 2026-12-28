import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls
import BtcLean.Impl.ISA.X86.Chain.Go.StateCall
import BtcLean.Impl.ISA.X86.Chain.PeriodScratch
import BtcLean.Impl.ISA.X86.Chain.PeriodStates

/-!
  # The search for a known state in btcd's loop over the periods on x86-64

  At the head of the loop that goes back the function looks for the state of a block in its map.
  The loop ends if the map has the state or if there is no block.

  Checked claims:
  * `leads_periodLook`: the loop ends, or the map does not have the state.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView StateView hashKey hashKey_at back)
open BtcLean.Impl.ISA.RV64.Chain (PeriodBlock PeriodSite)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o j' e v u fs : Word} {cap j k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r q : Nat → Word} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The function looks for the state of the next block. -/
theorem leads_periodLook (libs : PeriodLibs G S V W t o j') (facts : PeriodFacts G S V J r m)
    (le : j ≤ J.count) {s : State} (head : PeriodHead G S W J j ms c r m fs k s) :
    Leads G.p G.lib s fun s =>
      PeriodStop G S W J j ms c r m fs k s ∨ PeriodForward G S W J j j ms c r m fs k s ∨
        PeriodMiss G S W J j ms c r m fs k s := by
  obtain ⟨pc, q, g, heap, seg⟩ := s
  obtain ⟨pc_eq, seg_eq, e, cap, u, run, at0, at1, at2, at3, at6, at7, used⟩ := head
  dsimp only at pc_eq seg_eq run at0 at1 at2 at3 at6 at7
  subst pc_eq seg_eq
  have run' := run
  xperiod_open facts libs run
  rcases Nat.eq_or_lt_of_le le with last | lt
  · have none : back S J.a (j * J.period) = 0#64 := last ▸ facts.none
    xgo_run
    rw [ite_eq_left none]
    xgo_run 939
    rw [ite_eq_left none]
    xgo_run 939
    refine .done (.inr (.inl ⟨rfl, rfl, e, cap, run'.scratch libs facts (by dsimp only; region)
      ⟨jumps, header, index, work, time⟩ ?_, ?_, ?_, ?_, ?_, ?_⟩))
    case refine_1 => dsimp only; xgo_midway
    case refine_2 =>
      rw [last, periodState_end facts.len]
      simp only [↓readPut]
      rfl
    all_goals dsimp only
    all_goals xperiod_side
  · obtain ⟨x, y, l, block⟩ := facts.block lt
    have hash := block.chain.1.hash
    have some := block.chain.1.some
    have key : Shown (reads G.p) 1 (back S J.a (j * J.period) + 16#64, 32) := by
      simpa only [x.hash.2] using hash.shown
    have key' : Within S.I (back S J.a (j * J.period) + 16#64, 32) := by
      simpa only [x.hash.2] using hash.own
    have only : ∀ x' y' l', PeriodBlock G.base S J j x' y' l' → x' = x := fun x' y' l' other =>
      (List.cons.inj (other.eq.symm.trans block.eq)).1
    xgo_run
    rw [ite_eq_right some]
    xgo_run
    refine leads_recall libs.states now pool (c := c) (b := hashKey x.hash) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_1 =>
      simp only [↓readPut]
      refine libs.states.same map
        (pool.same (w := [(r 4 + 18446744073709551416#64, 144)]) ?_ ?_) <;> region
    case refine_18 =>
      simp only [↓readPut]
      refine hashKey_at ((hash.bytes still).same x.hash.2 ?_)
      region
    case refine_19 =>
      xgo_next q₁ heap₁ ⟨pool, bytes, map, elem, found, value⟩
      xgo_run
      rcases has : (c.lookup (hashKey x.hash)).isSome with _ | _
      · rw [has] at found
        rw [ite_eq_left (by rw [found]; decide)]
        refine .done (.inr (.inr ⟨rfl, rfl, e, cap, u, run'.next now pool map
          (fun s mem => (fresh s mem).last (pool.held s mem)) valid
          ⟨jumps, header, index, work, time⟩ (by dsimp only; xgo_midway) ?_ ?_ ?_ ?_ ?_, lt, ?_, ?_,
          ?_, ?_, ?_, ?_, used, fun x' y' l' other => by
            rw [only _ _ _ other]
            exact Option.not_isSome_iff_eq_none.mp (by rw [has]; decide)⟩))
        case false.refine_11 =>
          dsimp only
          simp only [readMemory]
          rcases used with ⟨rfl, _⟩ | rfl <;> decide
        all_goals dsimp only
        all_goals xperiod_side
      · rw [has] at found
        rw [ite_eq_right (by rw [found]; decide)]
        xgo_run 695
        rw [ite_eq_right some]
        refine .done (.inl ⟨rfl, rfl, e, cap, run'.next now pool map
          (fun s mem => (fresh s mem).last (pool.held s mem)) valid
          ⟨jumps, header, index, work, time⟩ (by dsimp only; xgo_midway) ?_ ?_ ?_ ?_ ?_, lt, ?_,
          ?_, ?_, ?_, ?_, ?_, fun x' y' l' other => by rw [only _ _ _ other, has]⟩)
        case refine_8 =>
          have small := facts.window.small.1
          simp only [↓readPut, narrow_ofNat]
          exact wide_small (by omega)
        all_goals dsimp only
        all_goals xperiod_side
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
