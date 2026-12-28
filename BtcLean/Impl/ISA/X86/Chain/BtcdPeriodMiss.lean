import BtcLean.Impl.ISA.RV64.Chain.PeriodBlock
import BtcLean.Impl.ISA.X86.Chain.BtcdPeriodRoom
import BtcLean.Impl.ISA.X86.Chain.BtcdPeriodStore
import BtcLean.Impl.ISA.X86.Chain.BtcdVoteAsk
import BtcLean.Impl.ISA.X86.Chain.Go.StateCall

/-!
  # A period with an unknown state in btcd's loop over the periods on x86-64

  If the vote had not started at the end of the period, then the function stores the state
  `defined` in its map. Otherwise it needs the state one period earlier.

  Checked claims:
  * `leads_periodMiss`: the loop ends with one more state in the map, or it goes on with one
    more block in the slice.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView StateView hashKey hashKey_at back)
open BtcLean.Impl.ISA.RV64.Chain (PeriodBlock PeriodSite insert_card)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o j' e v u fs : Word} {cap j k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r q : Nat → Word} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The function asks whether the vote had started. -/
theorem leads_periodMiss (libs : PeriodLibs G S V W t o j') (facts : PeriodFacts G S V J r m)
    (enough : 16 * G.fee + 176 + 32 * J.count + W.total c.keys.card ≤ k) {s : State}
    (miss : PeriodMiss G S W J j ms c r m fs k s) :
    Leads G.p G.lib s fun s =>
      (∃ ms' c' k', c'.keys.card ≤ c.keys.card + 1 ∧
        k ≤ k' + (15 * G.fee + 176 + W.total c.keys.card) ∧
        PeriodStop G S W J j ms' c' r m fs k' s) ∨
      PeriodHead G S W J (j + 1) ms c r m fs (k - (16 * G.fee + 176 + 32 * J.count)) s := by
  obtain ⟨pc, q, g, heap, seg⟩ := s
  obtain ⟨pc_eq, seg_eq, e, cap, u, run, lt, node, key, len, size, place, mark, used, unknown⟩ :=
    miss
  dsimp only at pc_eq seg_eq run node key len size place mark
  subst pc_eq seg_eq
  have run' := run
  xperiod_open facts libs run
  obtain ⟨x, y, l, block⟩ := facts.block lt
  have chain := block.chain
  have known := block.parent
  have low := block.low
  have hash := chain.1.hash
  have key' : Shown (reads G.p) 1 (back S J.a (j * J.period) + 16#64, 32) := by
    simpa only [x.hash.2] using hash.shown
  have own : Within S.I (back S J.a (j * J.period) + 16#64, 32) := by
    simpa only [x.hash.2] using hash.own
  xgo_run
  xgo_keep pool leads_pointerStarted libs.libs ⟨jumps, header, index, work, time⟩
    facts.site (fork := facts.fork) (h := x) (y := y) (l := l) with q₁ heap₁ ⟨answer, free⟩
  case call.ask => simpa only [↓readPut] using ask.same (by region)
  replace map := libs.states.same map bytes
  have ret₁ := ((show Same (r 4, 8) heap heap₁ by region).read .refl).trans ret
  have saved₁ := ((show Same (r 4 - 8#64, 8) heap heap₁ by region).read .refl).trans saved
  xgo_run
  by_cases begun : ∀ s ∈ J.F.start, s ≤ medianTimePast (x :: y :: l)
  · rw [ite_eq_left begun] at answer
    rw [ite_eq_right (by rw [answer]; decide)]
    have grow : 32 * (j + 1) ≤ 32 * J.count := by omega
    refine (leads_periodRoom (v := back S J.a (j * J.period))
      (k := k - (16 * G.fee + 176 + 32 * J.count)) libs facts
      (run'.next (now.less (by region) (by region) (by region) le_rfl ?_) pool map
      (fun s mem => (fresh s mem).last (pool.held s mem)) valid
      ⟨jumps, header, index, work, time⟩ (by xgo_midway) free (by region)
      (by region) (by region) (by region))
      (by have := facts.few; omega) ?_ ?_ ?_ ?_ ?_ used).bind fun s room => ?_
    case refine_1 => omega
    case refine_7 =>
      obtain ⟨pc, q, g, heap, seg⟩ := s
      obtain ⟨pc_eq, seg_eq, e, cap, run, more, at0, at1, at2, at7, node⟩ := room
      dsimp only at pc_eq seg_eq run at0 at1 at2 at7 node
      subst pc_eq seg_eq
      exact (leads_periodStore libs facts run more lt at0 at1 at2 at7 node
        (block.eq ▸ begun)).mono fun _ => .inr
    case refine_2 => exact ((show Same (r 4 + 18446744073709551528#64, 8) heap heap₁ by
        region).read .refl).trans node
    case refine_3 => exact ((show Same (r 4 + 18446744073709551496#64, 8) heap heap₁ by
        region).read .refl).trans len
    case refine_4 => exact ((show Same (r 4 + 18446744073709551504#64, 8) heap heap₁ by
        region).read .refl).trans size
    case refine_5 => exact ((show Same (r 4 + 18446744073709551536#64, 8) heap heap₁ by
        region).read .refl).trans place
    case refine_6 => exact ((show Same (r 4 + 18446744073709551491#64, 1) heap heap₁ by
        region).read .refl).trans mark
  · rw [ite_eq_right begun] at answer
    rw [ite_eq_left answer]
    xgo_run
    refine leads_remember libs.states now pool (c := c) (b := hashKey x.hash) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_19 =>
      simp only [↓readPut]
      refine hashKey_at ((hash.bytes still).same x.hash.2 ?_)
      region
    case refine_1 =>
      simp only [↓readPut]
      refine libs.states.same map
        (pool.same (w := [(r 4 + 18446744073709551416#64, 144)]) ?_ ?_) <;> region
    case refine_20 =>
      xgo_next q₂ heap₂ ⟨rest, ⟨pool, fresh'⟩, apart, slot, rule⟩
      have place' := pool.away _ (.head _)
      have ret₂ := ((show Same (r 4, 8) heap₁ heap₂ by region).read .refl).trans ret₁
      have saved₂ := ((show Same (r 4 - 8#64, 8) heap₁ heap₂ by region).read .refl).trans saved₁
      xgo_run 695
      rw [ite_eq_right chain.1.some]
      obtain ⟨now, pool, same, -⟩ := now.put pool apart
        (m' := storeLE 1 heap₂ (q₂ 0) 0#64) (by region)
      refine .done (.inl ⟨_, _, _, insert_card, ?_, rfl, rfl, e, cap, run'.next now pool
        (rule _ 0 same (by simp only [readMemory]; rfl) (by decide)) (fun s mem => ?_) ?_
        ⟨jumps, header, index, work, time⟩ (by dsimp only; xgo_midway) ?_ ?_ ?_ ?_ ?_, lt, ?_,
        ?_, ?_, ?_, ?_, ?_, fun x' y' l' other => ?_⟩)
      case refine_1 => omega
      case refine_2 => exact ((fresh' s mem).last (pool.held s mem)).trace fresh
      case refine_3 =>
        refine block.valid ?_ valid
        rw [periodState_early (by have := facts.two; omega) facts.len lt
          (not_le.mp (SoftFork.begin_le.not.mpr (block.eq ▸ begun)))]
        rfl
      case refine_11 =>
        have small := facts.window.small.1
        simp only [↓readPut, narrow_ofNat]
        exact wide_small (by omega)
      case refine_15 =>
        rw [(List.cons.inj (other.eq.symm.trans block.eq)).1, Finmap.lookup_insert]
        rfl
      all_goals dsimp only
      all_goals try xperiod_side
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
