import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls
import BtcLean.Impl.ISA.X86.Chain.Go.StateCall
import BtcLean.Impl.ISA.X86.Chain.PeriodScratch
import BtcLean.Impl.ISA.X86.Chain.PeriodStates

/-!
  # The first known state in btcd's loop over the periods on x86-64

  The function reads the state of the block at the end of the loop that goes back from its map.
  The slice then has the blocks for the loop that goes forward again.

  Checked claims:
  * `leads_periodKnown`: the loop that goes forward starts with the right state.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView StateView hashKey hashKey_at back)
open BtcLean.Impl.ISA.RV64.Chain (PeriodBlock PeriodSite)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o j' fs : Word} {j k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function reads the state of the period from its map. -/
theorem leads_periodKnown (libs : PeriodLibs G S V W t o j') (facts : PeriodFacts G S V J r m)
    {s : State} (stop : PeriodStop G S W J j ms c r m fs k s) :
    Leads G.p G.lib s (PeriodForward G S W J j j ms c r m fs k) := by
  obtain ⟨pc, q, g, heap, seg⟩ := s
  obtain ⟨pc_eq, seg_eq, e, cap, run, lt, at0, at2, at3, at7, len, place, present⟩ := stop
  dsimp only at pc_eq seg_eq run at0 at2 at3 at7 len place
  subst pc_eq seg_eq
  have run' := run
  xperiod_open facts libs run
  have small := facts.window.small.1
  obtain ⟨x, y, l, block⟩ := facts.block lt
  have hash := block.chain.1.hash
  have some := block.chain.1.some
  have key : Shown (reads G.p) 1 (back S J.a (j * J.period) + 16#64, 32) := by
    simpa only [x.hash.2] using hash.shown
  have key' : Within S.I (back S J.a (j * J.period) + 16#64, 32) := by
    simpa only [x.hash.2] using hash.own
  replace present := present x y l block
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
    rw [present] at found
    obtain ⟨n, at_⟩ := Option.isSome_iff_exists.mp present
    have right := block.read valid at_
    replace value := value n at_
    xgo_run
    rw [ite_eq_right (by rw [found]; decide)]
    xgo_run 939
    refine .done ⟨rfl, rfl, e, cap, run'.next now pool map
      (fun s mem => (fresh s mem).last (pool.held s mem)) valid
      ⟨jumps, header, index, work, time⟩ (by dsimp only; xgo_midway) ?_ ?_ ?_ ?_ ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    case refine_6 =>
      dsimp only
      simp only [↓readPut]
      have code := stateCode_lt (periodState J.F J.period J.threshold J.chain j)
      rw [right]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    case refine_8 =>
      simp only [↓readPut, narrow_ofNat]
      exact wide_small (by omega)
    all_goals dsimp only
    all_goals try xperiod_side
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
