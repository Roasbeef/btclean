import BtcLean.Impl.ISA.RV64.Chain.BtcdPeriodKnown

/-!
  # One turn of btcd's loop that goes forward over the periods on RV64

  The function takes the last block of the next period from its slice. It computes the state
  behind this block from the state one period earlier and stores it in its map.

  Checked claims:
  * `leads_periodJudge`: the function has the state of the next period.
  * `leads_periodAdvance`: the loop goes on with the state of the next period.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o g g' e v u : Word} {cap j n k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r q : Nat → Word} {m heap : Memory}

/-- The function has the new state in X10. It has not stored it yet. -/
def PeriodJudged (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (j n : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (k : Nat) (s : State) : Prop :=
  s.pc = 0x2ecd6a#64 ∧ ∃ e cap, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧
    s.regs 10 = BitVec.ofNat 64 (stateCode (periodState J.F J.period J.threshold J.chain n)) ∧
    s.regs 11 = 0#64 ∧
    readLE s.mem (r 2 + 18446744073709551520#64) 8 = BitVec.ofNat 64 n ∧
    readLE s.mem (r 2 + 18446744073709551528#64) 8 = back S J.a (n * J.period) ∧
    readLE s.mem (r 2 + 18446744073709551544#64) 8 = e

set_option maxRecDepth 65536 in
/-- The function computes the state of the next period. -/
theorem leads_periodJudge (libs : PeriodLibs G S V W t o g g') (facts : PeriodFacts G S V J r)
    (le : j ≤ J.count) (lt : n < j) {s : State}
    (head : PeriodForward G S W J j (n + 1) ms c r m (k + (36 * G.fee + 352)) s) :
    Leads G.p G.lib s (PeriodJudged G S W J j n ms c r m k) := by
  obtain ⟨pc, q, heap⟩ := s
  obtain ⟨pc_eq, e, cap, run, at5, at6, at9, at10, place⟩ := head
  dsimp only at pc_eq run at5 at6 at9 at10 place
  subst pc_eq
  have run' := run
  period_open facts libs run
  obtain ⟨x, y, l, block⟩ := facts.block (lt.trans_le le)
  have few := facts.few
  have down : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
    bv_omega
  have there : e + BitVec.ofNat 64 (8 * n) = BitVec.ofNat 64 n <<< 3 + e := by bv_omega
  have part := word_part (n := cap) e (lt.trans_le room.1)
  have own := word_owned list (lt.trans_le room.1)
  have item := picks n lt
  rw [there] at part own item
  rw [down] at at6
  go_run
  rw [ite_eq_right (by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
    omega)]
  go_run 744
  generalize BitVec.ofNat 64 n <<< 3 + e = d at part own item ⊢
  have far' : Away (d, 8) [(r 2 + 18446744073709551416#64, 152), (r 2 + 8#64, 40),
    (J.i + 40#64, 4), (r 13, 16)] := fun s mem => (far s mem).mono part
  go_run
  have long : J.period ≤ l.length + 2 := by
    rw [block.len]
    exact Nat.le_mul_of_pos_left _ (by omega)
  go_keep pool leads_step libs.steps (code := ⟨jumps, votes, header, index, work, time⟩)
    (s := periodState J.F J.period J.threshold J.chain (n + 1)) (h := x) (y := y) (l := l)
    (T := J.T) (f := J.f) (n := J.n) (F := J.F) (d := J.d) (b := J.b) (i := J.i)
    (period := J.period) (threshold := J.threshold) with q₁ heap₁ ⟨answer, fine, free⟩
  case call.call =>
    exact ⟨facts.site, facts.fork, facts.window, by simpa only [↓readPut] using block.chain,
      block.parent, block.low, long,
      by simp only [↓readPut]; rfl, by simpa only [↓readPut] using ask.same (by region),
      by simp only [↓readPut], free_same free (by region)⟩
  replace map := libs.states.same map bytes
  refine .done ⟨rfl, e, cap, run'.next (now.cheaper (by omega)) pool map
    (fun s mem => (fresh s mem).last (pool.held s mem)) valid
    ⟨jumps, votes, header, index, work, time⟩ ?_ ?_ free ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  case refine_8 =>
    rw [answer, periodState_step (by have := facts.two; omega) facts.len (lt.trans_le le)
      (SoftFork.begin_le.mpr (voted n lt)), block.eq]
    rfl
  all_goals period_side

set_option maxRecDepth 65536 in
/-- The function stores the new state in its map. -/
theorem leads_periodAdvance (libs : PeriodLibs G S V W t o g g') (facts : PeriodFacts G S V J r)
    (le : j ≤ J.count) (lt : n < j) {s : State}
    (judged : PeriodJudged G S W J j n ms c r m (k + W.total c.keys.card) s) :
    Leads G.p G.lib s fun s =>
      ∃ ms' c', c'.keys.card ≤ c.keys.card + 1 ∧ PeriodForward G S W J j n ms' c' r m k s := by
  obtain ⟨pc, q, heap⟩ := s
  obtain ⟨pc_eq, e, cap, run, at10, at11, index_, node, place⟩ := judged
  dsimp only at pc_eq run at10 at11 index_ node place
  subst pc_eq
  have run' := run
  period_open facts libs run
  obtain ⟨x, y, l, block⟩ := facts.block (lt.trans_le le)
  have chain := block.chain
  have hash := chain.1.hash
  have shown' := chain.1.shown
  have key' : Shown G.p.readable 1 (back S J.a (n * J.period) + 16#64, 32) := by
    simpa only [x.hash.2] using hash.shown
  have own : Within S.I (back S J.a (n * J.period) + 16#64, 32) := by
    simpa only [x.hash.2] using hash.own
  obtain ⟨u, state⟩ : ∃ u,
      stateCode (periodState J.F J.period J.threshold J.chain n) = u := ⟨_, rfl⟩
  have small : u < 5 := state ▸ stateCode_lt _
  rw [state] at at10
  go_run
  refine leads_remember libs.states now pool (c := c) (b := hashKey x.hash) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_1 =>
    simp only [↓readPut]
    refine libs.states.same map
      (pool.same (w := [(r 2 + 18446744073709551416#64, 152)]) ?_ ?_) <;> region
  case refine_14 =>
    simp only [↓readPut]
    refine hashKey_at ((hash.bytes still).same x.hash.2 ?_)
    region
  case refine_15 =>
    go_next q₂ heap₂ ⟨rest, ⟨pool, fresh'⟩, apart, slot, rule⟩
    have place' := pool.away _ (.head _)
    go_run 734
    have flat : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 u)) =
        BitVec.ofNat 64 u := by
      interval_cases u <;> rfl
    rw [flat] at jumps votes header index work time ⊢
    obtain ⟨now, pool, same, -⟩ := now.put pool apart
      (m' := storeLE 1 heap₂ (q₂ 10) (BitVec.ofNat 64 u)) (by region)
    refine .done ⟨_, _, insert_card, rfl, e, cap, run'.next (now.cheaper (by omega)) pool
      (rule _ u same (by simp only [readMemory]; interval_cases u <;> rfl) (by omega))
      (fun s mem => ?_) (block.valid state.symm valid) ⟨jumps, votes, header, index, work, time⟩
      ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_1 => exact ((fresh' s mem).last (pool.held s mem)).trace fresh
    all_goals dsimp only
    case refine_10 => simp only [↓readPut, state]
    all_goals period_side
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
