import BtcLean.Impl.ISA.RV64.Chain.BtcdPeriodStore
import BtcLean.Impl.ISA.RV64.Chain.PeriodBlock
import BtcLean.Impl.ISA.RV64.Chain.PeriodScratch

/-!
  # The search for a known state in btcd's loop over the periods on RV64

  At the head of the loop that goes back the function looks for the state of a block in its map.
  The loop ends if the map has the state or if there is no block.

  Checked claims:
  * `leads_periodLook`: the loop ends, or the map does not have the state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o g g' e v u : Word} {cap j k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r q : Nat → Word} {m heap : Memory}

/-- The loop that goes back has ended with the last blocks of `j` periods in the slice. The map
has the state of the next one, unless there is none. -/
def PeriodStop (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (j : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (k : Nat) (s : State) : Prop :=
  s.pc = 0x2f1c80#64 ∧ ∃ e cap, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧
    s.regs 5 = back S J.a (j * J.period) ∧ s.regs 7 = BitVec.ofNat 64 j ∧ s.regs 9 = e ∧
    s.regs 10 = BitVec.ofNat 64 J.period ∧
    readLE s.mem (r 2 + 18446744073709551504#64) 8 = BitVec.ofNat 64 j ∧
    readLE s.mem (r 2 + 18446744073709551544#64) 8 = e ∧
    ∀ x y l, PeriodBlock G S J j x y l → (c.lookup (hashKey x.hash)).isSome

/-- The map does not have the state of the last block of the period `j`. -/
def PeriodMiss (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (j : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (k : Nat) (s : State) : Prop :=
  s.pc = 0x2f1b56#64 ∧ ∃ e cap u, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧
    readLE s.mem (r 2 + 18446744073709551536#64) 8 = back S J.a (j * J.period) ∧
    readLE s.mem (r 2 + 18446744073709551560#64) 8 = back S J.a (j * J.period) + 16#64 ∧
    readLE s.mem (r 2 + 18446744073709551504#64) 8 = BitVec.ofNat 64 j ∧
    readLE s.mem (r 2 + 18446744073709551512#64) 8 = BitVec.ofNat 64 cap ∧
    readLE s.mem (r 2 + 18446744073709551544#64) 8 = e ∧
    readLE s.mem (r 2 + 18446744073709551499#64) 1 = u ∧
    (u = 0#64 ∧ j = 0 ∧ cap = 0 ∨ u = 1#64) ∧ j < J.count ∧
    ∀ x y l, PeriodBlock G S J j x y l → c.lookup (hashKey x.hash) = none

set_option maxRecDepth 65536 in
/-- The function looks for the state of the next block. -/
theorem leads_periodLook (libs : PeriodLibs G S V W t o g g') (facts : PeriodFacts G S V J r)
    (le : j ≤ J.count) {s : State} (head : PeriodHead G S W J j ms c r m k s) :
    Leads G.p G.lib s fun s =>
      PeriodStop G S W J j ms c r m k s ∨ PeriodMiss G S W J j ms c r m k s := by
  obtain ⟨pc, q, heap⟩ := s
  obtain ⟨pc_eq, e, cap, u, run, at5, at6, at7, at8, at9, at10, used⟩ := head
  dsimp only at pc_eq run at5 at6 at7 at8 at9 at10
  subst pc_eq
  have run' := run
  period_open facts libs run
  rcases Nat.eq_or_lt_of_le le with last | lt
  · have none : back S J.a (j * J.period) = 0#64 := last ▸ facts.none
    go_run
    rw [ite_eq_left none]
    refine .done (.inl ⟨rfl, e, cap, run'.scratch libs facts (by dsimp only; region)
      ⟨jumps, votes, header, index, work, time⟩ ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x y l block =>
        absurd none block.chain.1.some⟩)
    all_goals dsimp only
    all_goals period_side
  · obtain ⟨x, y, l, block⟩ := facts.block lt
    have hash := block.chain.1.hash
    have some := block.chain.1.some
    have key : Shown G.p.readable 1 (back S J.a (j * J.period) + 16#64, 32) := by
      simpa only [x.hash.2] using hash.shown
    have key' : Within S.I (back S J.a (j * J.period) + 16#64, 32) := by
      simpa only [x.hash.2] using hash.own
    have only : ∀ x' y' l', PeriodBlock G S J j x' y' l' → x' = x := fun x' y' l' other =>
      (List.cons.inj (other.eq.symm.trans block.eq)).1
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
      go_run
      rcases has : (c.lookup (hashKey x.hash)).isSome with _ | _
      · rw [ite_eq_left (by decide)]
        refine .done (.inr ⟨rfl, e, cap, u, run'.next now pool ?_
          (fun s mem => (fresh s mem).last (pool.held s mem)) valid
          ⟨jumps, votes, header, index, work, time⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, used, lt, fun x' y' l' other => ?_⟩)
        case refine_15 =>
          simp only [readMemory]
          rcases used with ⟨rfl, _⟩ | rfl <;> decide
        case refine_16 =>
          rw [only _ _ _ other]
          exact Option.not_isSome_iff_eq_none.mp (by rw [has]; decide)
        all_goals try dsimp only
        all_goals period_side
      · rw [ite_eq_right (by decide)]
        go_run 544
        refine .done (.inl ⟨rfl, e, cap, run'.next now pool ?_
          (fun s mem => (fresh s mem).last (pool.held s mem)) valid
          ⟨jumps, votes, header, index, work, time⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, fun x' y' l' other => ?_⟩)
        case refine_16 => rw [only _ _ _ other, has]
        all_goals try dsimp only
        all_goals period_side
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
