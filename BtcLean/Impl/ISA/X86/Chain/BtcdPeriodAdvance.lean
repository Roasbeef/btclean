import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.PeriodBlock
import BtcLean.Impl.ISA.X86.Chain.BtcdPeriodKnown
import BtcLean.Impl.ISA.X86.Chain.ThresholdStep

/-!
  # One turn of btcd's loop that goes forward over the periods on x86-64

  The function takes the last block of the next period from its slice. It computes the state
  behind this block from the state one period earlier and stores it in its map.

  Checked claims:
  * `leads_periodJudge`: the function has the state of the next period.
  * `leads_periodAdvance`: the loop goes on with the state of the next period.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView StateView hashKey hashKey_at back word_owned
  word_part)
open BtcLean.Impl.ISA.RV64.Chain (PeriodBlock PeriodSite free_same insert_card)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o j' e v u fs : Word} {cap j n k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r q : Nat → Word} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The function computes the state of the next period. -/
theorem leads_periodJudge (libs : PeriodLibs G S V W t o j') (facts : PeriodFacts G S V J r m)
    (step : ThresholdStep G V J.T J.f J.n J.F J.i J.period J.threshold J.chain)
    (le : j ≤ J.count) (lt : n < j) {s : State}
    (head : PeriodForward G S W J j (n + 1) ms c r m fs (k + (36 * G.fee + 352)) s) :
    Leads G.p G.lib s (PeriodJudged G S W J j n ms c r m fs k) := by
  obtain ⟨pc, q, g, heap, seg⟩ := s
  obtain ⟨pc_eq, seg_eq, e, cap, run, at0, at2, at3, at7, place⟩ := head
  dsimp only at pc_eq seg_eq run at0 at2 at3 at7 place
  subst pc_eq seg_eq
  have run' := run
  xperiod_open facts libs run
  obtain ⟨x, y, l, block⟩ := facts.block (lt.trans_le le)
  have few := facts.few
  have down : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
    bv_omega
  have part := word_part (n := cap) e (lt.trans_le room.1)
  have own := word_owned list (lt.trans_le room.1)
  have item := picks n lt
  rw [down] at at2
  xgo_run
  rw [ite_eq_right (by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
    omega)]
  xgo_run
  have suffix : x :: y :: l <:+ J.chain := block.eq ▸ List.drop_suffix _ _
  have long : J.period ≤ l.length + 2 := by
    rw [block.len]
    exact Nat.le_mul_of_pos_left _ (by omega)
  xgo_keep pool step.step S _ _ _ _ J.d J.b
    (periodState J.F J.period J.threshold J.chain (n + 1)) x y l t o j' libs.libs libs.logs
    libs.logger with q₁ heap₁ ⟨answer, fine, free⟩
  case call.a => exact ⟨jumps, header, index, work, time⟩
  case call.a =>
    exact ⟨facts.site, facts.fork, facts.window, by simpa only [↓readPut] using block.chain,
      block.parent, block.low, long, by simp only [↓readPut],
      by simpa only [↓readPut] using ask.same (by region),
      by simp only [↓readPut]; rw [BitVec.setWidth_setWidth_of_le _ (by decide)]; simp,
      free_same free (by region)⟩
  case call.a => exact BitVec.setWidth_ofNat_of_le (by decide) _
  replace map := libs.states.same map bytes
  have ret₁ := ((show Same (r 4, 8) heap heap₁ by region).read .refl).trans ret
  have saved₁ := ((show Same (r 4 - 8#64, 8) heap heap₁ by region).read .refl).trans saved
  refine .done ⟨rfl, rfl, e, cap, run'.next (now.less (by region) (by region) (by region) le_rfl
      (by omega)) pool map (fun s mem => (fresh s mem).last (pool.held s mem)) valid
    ⟨jumps, header, index, work, time⟩ (by xgo_midway) free (by dsimp only; region)
    (by dsimp only; region) (by dsimp only; region) (by dsimp only; region), ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  case refine_1 =>
    rw [answer, periodState_step (by have := facts.two; omega) facts.len (lt.trans_le le)
      (SoftFork.begin_le.mpr (voted n lt)), block.eq]
    rfl
  case refine_2 => exact fine
  case refine_3 =>
    refine (read_spares spares (show Part (r 4 + 18446744073709551512#64, 8)
      (r 4 + 18446744073709551416#64, 144) by region) (.head _) (by region)).trans ?_
    simp only [readMemory]
  case refine_4 =>
    refine (read_spares spares (show Part (r 4 + 18446744073709551520#64, 8)
      (r 4 + 18446744073709551416#64, 144) by region) (.head _) (by region)).trans ?_
    simp only [readMemory]
  case refine_5 =>
    exact ((show Same (r 4 + 18446744073709551536#64, 8) heap heap₁ by region).read
      .refl).trans place

set_option maxRecDepth 65536 in
/-- The function stores the new state in its map. -/
theorem leads_periodAdvance (libs : PeriodLibs G S V W t o j') (facts : PeriodFacts G S V J r m)
    (le : j ≤ J.count) (lt : n < j) {s : State}
    (judged : PeriodJudged G S W J j n ms c r m fs (k + W.total c.keys.card) s) :
    Leads G.p G.lib s fun s =>
      ∃ ms' c', c'.keys.card ≤ c.keys.card + 1 ∧ PeriodForward G S W J j n ms' c' r m fs k s := by
  obtain ⟨pc, q, g, heap, seg⟩ := s
  obtain ⟨pc_eq, seg_eq, e, cap, run, at0, at3, index_, node, place⟩ := judged
  dsimp only at pc_eq seg_eq run at0 at3 index_ node place
  subst pc_eq seg_eq
  have run' := run
  xperiod_open facts libs run
  obtain ⟨x, y, l, block⟩ := facts.block (lt.trans_le le)
  have chain := block.chain
  have hash := chain.1.hash
  have shown' := chain.1.shown
  have key' : Shown (reads G.p) 1 (back S J.a (n * J.period) + 16#64, 32) := by
    simpa only [x.hash.2] using hash.shown
  have own : Within S.I (back S J.a (n * J.period) + 16#64, 32) := by
    simpa only [x.hash.2] using hash.own
  obtain ⟨u, state⟩ : ∃ u,
      stateCode (periodState J.F J.period J.threshold J.chain n) = u := ⟨_, rfl⟩
  have small : u < 5 := state ▸ stateCode_lt _
  rw [state] at at0
  have first : Shown (reads G.p) 1 (back S J.a (n * J.period), 1) :=
    ⟨Nat.mod_one _, shown'.read.1.trans' (Nat.add_le_add_left (show 1 ≤ 120 by omega) _),
      fun i lt => shown'.read.2 i (lt.trans (show 1 < 120 by omega))⟩
  xgo_run
  refine leads_remember libs.states now pool (c := c) (b := hashKey x.hash) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_1 =>
    simp only [↓readPut]
    refine libs.states.same map
      (pool.same (w := [(r 4 + 18446744073709551416#64, 144)]) ?_ ?_) <;> region
  case refine_19 =>
    simp only [↓readPut]
    refine hashKey_at ((hash.bytes still).same x.hash.2 ?_)
    region
  case refine_20 =>
    xgo_next q₂ heap₂ ⟨rest, ⟨pool, fresh'⟩, apart, slot, rule⟩
    have place' := pool.away _ (.head _)
    have ret₂ := ((show Same (r 4, 8) heap heap₂ by region).read .refl).trans ret
    have saved₂ := ((show Same (r 4 - 8#64, 8) heap heap₂ by region).read .refl).trans saved
    xgo_run 939
    have flat : BitVec.setWidth 64 (BitVec.setWidth 8 (q 0)) = BitVec.ofNat 64 u := by
      rw [at0]
      interval_cases u <;> rfl
    rw [flat] at jumps header index work time ⊢
    obtain ⟨now, pool, same, -⟩ := now.put pool apart
      (m' := storeLE 1 heap₂ (q₂ 0) (BitVec.ofNat 64 u)) (by region)
    refine .done ⟨_, _, insert_card, rfl, rfl, e, cap, run'.next
      (now.less (by region) (by region) (by region) le_rfl (by omega)) pool
      (rule _ u same (by simp only [readMemory]; interval_cases u <;> rfl) (by omega))
      (fun s mem => ?_) (block.valid state.symm valid) ⟨jumps, header, index, work, time⟩
      ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_1 => exact ((fresh' s mem).last (pool.held s mem)).trace fresh
    all_goals dsimp only
    case refine_2 => xgo_midway
    case refine_8 => simp only [↓readPut, state]
    case refine_10 =>
      have small := facts.window.small.1
      simp only [↓readPut, narrow_ofNat]
      exact wide_small (by omega)
    all_goals xperiod_side
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
