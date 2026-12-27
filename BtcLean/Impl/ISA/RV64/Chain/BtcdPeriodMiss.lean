import BtcLean.Impl.ISA.RV64.Chain.BtcdPeriodLook
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun

/-!
  # A period with an unknown state in btcd's loop over the periods on RV64

  If the vote had not started at the end of the period, then the function stores the state
  `defined` in its map. Otherwise it needs the state one period earlier.

  Checked claims:
  * `leads_periodMiss`: the loop ends with one more state in the map, or it goes on with one
    more block in the slice.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o g g' e v u : Word} {cap j k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r q : Nat → Word} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The function asks whether the vote had started. -/
theorem leads_periodMiss (libs : PeriodLibs G S V W t o g g') (facts : PeriodFacts G S V J r)
    (enough : 16 * G.fee + 176 + 32 * J.count + W.total c.keys.card ≤ k) {s : State}
    (miss : PeriodMiss G S W J j ms c r m k s) :
    Leads G.p G.lib s fun s =>
      (∃ ms' c' k', c'.keys.card ≤ c.keys.card + 1 ∧
        k ≤ k' + (15 * G.fee + 176 + W.total c.keys.card) ∧ PeriodStop G S W J j ms' c' r m k' s) ∨
      PeriodHead G S W J (j + 1) ms c r m (k - (16 * G.fee + 176 + 32 * J.count)) s := by
  obtain ⟨pc, q, heap⟩ := s
  obtain ⟨pc_eq, e, cap, u, run, node, key, len, size, place, mark, used, lt, unknown⟩ := miss
  dsimp only at pc_eq run node key len size place mark
  subst pc_eq
  have run' := run
  period_open facts libs run
  obtain ⟨x, y, l, block⟩ := facts.block lt
  have chain := block.chain
  have known := block.parent
  have low := block.low
  have hash := chain.1.hash
  have key' : Shown G.p.readable 1 (back S J.a (j * J.period) + 16#64, 32) := by
    simpa only [x.hash.2] using hash.shown
  have own : Within S.I (back S J.a (j * J.period) + 16#64, 32) := by
    simpa only [x.hash.2] using hash.own
  go_run
  go_keep pool leads_voteStarted libs.steps.bulk libs.steps.libs
    (code := ⟨jumps, votes, header, index, work, time⟩) facts.site facts.fork (h := x) (y := y)
    (l := l) with q₁ heap₁ ⟨answer, free⟩
  replace map := libs.states.same map bytes
  by_cases begun : ∀ s ∈ J.F.start, s ≤ medianTimePast (x :: y :: l)
  · rw [ite_eq_left begun] at answer
    go_run 268
    have grow : 32 * (j + 1) ≤ 32 * J.count := by omega
    refine (leads_periodRoom (v := back S J.a (j * J.period))
      (k := k - (16 * G.fee + 176 + 32 * J.count)) libs facts
      (run'.next (now.cheaper ?_) pool map
      (fun s mem => (fresh s mem).last (pool.held s mem)) valid
      ⟨jumps, votes, header, index, work, time⟩ ?_ ?_ free ?_ ?_ ?_ ?_ ?_)
      (by have := facts.few; omega) ?_ ?_ ?_ ?_ ?_ used).bind fun s room => ?_
    case refine_1 => omega
    case refine_14 =>
      obtain ⟨pc, q, heap⟩ := s
      obtain ⟨pc_eq, e, cap, run, more, at5, at6, at9, at11, node⟩ := room
      dsimp only at pc_eq run at5 at6 at9 at11 node
      subst pc_eq
      exact (leads_periodStore libs facts run more lt at5 at6 at9 at11 node
        (block.eq ▸ begun)).mono fun _ => .inr
    all_goals period_side
  · rw [ite_eq_right begun] at answer
    go_run
    refine leads_remember libs.states now pool (c := c) (b := hashKey x.hash) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_14 => exact hashKey_at ((hash.bytes still).same x.hash.2 (by region))
    case refine_15 =>
      go_next q₂ heap₂ ⟨rest, ⟨pool, fresh'⟩, apart, slot, rule⟩
      have place := pool.away _ (.head _)
      go_run 544
      obtain ⟨now, pool, same, -⟩ := now.put pool apart
        (m' := storeLE 1 heap₂ (q₂ 10) 0#64) (by region)
      refine .done (.inl ⟨_, _, _, insert_card, ?_, rfl, e, cap, run'.next now pool
        (rule _ 0 same (by simp only [readMemory]; rfl) (by decide)) (fun s mem => ?_) ?_
        ⟨jumps, votes, header, index, work, time⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, fun x' y' l' other => ?_⟩)
      case refine_1 => omega
      case refine_2 =>
        exact ((fresh' s mem).last (pool.held s mem)).trace fresh
      case refine_3 =>
        refine block.valid ?_ valid
        rw [periodState_early (by have := facts.two; omega) facts.len lt
          (not_le.mp (SoftFork.begin_le.not.mpr (block.eq ▸ begun)))]
        rfl
      case refine_18 =>
        rw [(List.cons.inj (other.eq.symm.trans block.eq)).1, Finmap.lookup_insert]
        rfl
      all_goals try dsimp only
      all_goals period_side
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
