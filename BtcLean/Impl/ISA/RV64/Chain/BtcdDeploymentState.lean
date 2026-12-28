import BtcLean.Impl.ISA.RV64.Chain.BtcdThresholdState
import BtcLean.Impl.ISA.RV64.Chain.Go.DeploymentsAt

/-!
  # btcd's answer about a soft fork on RV64

  `deploymentState` finds the parameters and the map of a soft fork by its number. Then it calls
  `thresholdState`.

  Checked claims:
  * `leads_deploymentState`: the function returns the state of the fork by the rules of btcd.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView}
  {t o g g' : Word} {T : Hash256 → List BlockHeader} {f : List (BitVec 8) → Word}
  {n period threshold cost id : Nat} {F : Nat → SoftFork} {a i : Word} {p : Nat → Word}
  {l : List BlockHeader} {old : List (Word × Nat)} {r : Nat → Word} {m : Memory}
  {c : Finmap fun _ : List (BitVec 8) => Nat}

private theorem low_number (lt : id < 6) :
    BitVec.ofNat 64 id <<< 32 >>> 32 = BitVec.ofNat 64 id := by
  interval_cases id <;> rfl

private theorem cell_offset (lt : id < 6) :
    BitVec.ofNat 64 id <<< 32 >>> 29 = BitVec.ofNat 64 (8 * id) := by
  interval_cases id <;> rfl

set_option maxRecDepth 65536 in
/-- `deploymentState` returns the state of the fork `id` for the block behind the chain `l`. -/
theorem leads_deploymentState (libs : PeriodLibs G S V W t o g g') (code : VoteCode G m)
    (site : VoteSite G S V T (r 10) i f n) (window : WindowAt G S (r 10) period threshold)
    (forks : DeploymentsAt G S (r 10) a F p) (two : 2 ≤ period) (few : l.length / period < 2 ^ 24)
    (chain : ChainAt G S (r 11) l) (known : ∀ s x t, l = s ++ x :: t → T x.hash = x :: t)
    (number : r 12 = BitVec.ofNat 64 id) (lt : id < 6) (free : readLE m (i + 40#64) 4 = 0#64)
    (states : StatesAt G W T (F id) period threshold m (p id) old c)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (i + 40#64, 4)] old
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96 + 200 + 72) cost)
    (cheap : G.fee + periodCost G W (l.length / period) c.keys.card ≤ cost)
    (able : ∀ s ∈ old, Able G S s) (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24)) :
    Leads G.p G.lib ⟨btcdRV64DeploymentStateBase, r, m⟩
      (Returned G ⟨btcdRV64DeploymentStateBase, r, m⟩
        ([(r 2 + 8#64, 24), (i + 40#64, 4)] ++ old) cost fun q heap =>
          q 10 = BitVec.ofNat 64 (stateCode ((F id).state period threshold l)) ∧ q 11 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64 ∧
          ∃ ms c', StatesAt G W T (F id) period threshold heap (p id) ms c' ∧
            c'.keys.card ≤ c.keys.card + l.length / period ∧ ∀ s ∈ ms, Fresh G m heap old s) := by
  obtain ⟨jumps, votes, header, index, work, time⟩ := code
  have rt := libs.steps.libs.rt
  have lock := site.lock
  have shown₁ := window.shown
  have own₁ := window.own
  have shown₂ := forks.first
  have shown₃ := forks.shown
  have own₃ := forks.own
  have place := forks.place
  have size := forks.size
  have pool := ready.pool (l := []) able (fun _ _ => away_nil) (n := 72) (by omega) rfl
  have ready' := ready.known (l := [])
  clear ready able
  go_start 72
  replace now := now.widen (hs := old)
  simp only [subLiteral, List.cons_append, List.nil_append, List.append_nil] at pool now
  go_run
  have wide := low_number lt
  have value : (BitVec.ofNat 64 id).toNat = id := by
    rw [BitVec.toNat_ofNat]
    omega
  rw [wide, value, ite_eq_right (by omega)]
  go_run
  rw [wide, value, ite_eq_right (by omega)]
  go_run
  have fork := forks.fork id lt
  have entry : readLE S.start (r 10 + 48#64) 8 + (232#64 + 48#64 * BitVec.ofNat 64 id) =
      readLE S.start (r 10 + 48#64) 8 + 232#64 + BitVec.ofNat 64 (48 * id) := by
    rw [BitVec.ofNat_mul, BitVec.add_assoc]
  rw [entry]
  generalize readLE S.start (r 10 + 48#64) 8 + 232#64 + BitVec.ofNat 64 (48 * id) = d at fork ⊢
  have type : Within S.I (0x561880#64, 48) := libs.steps.libs.votes.asked.own
  have width : readLE S.start 0x561880#64 8 = 16#64 :=
    libs.steps.libs.votes.asked.read 0 8 16 (by decide)
  rw [value, ite_eq_right (by omega)]
  go_run
  have offset := cell_offset lt
  have cell := word_shown forks.cells lt
  have cell' := forks.cells'.part (word_part (n := 6) a lt)
  have map := forks.map id lt
  rw [offset] at jumps votes header index work time ⊢
  generalize a + BitVec.ofNat 64 (8 * id) = e at cell cell' map jumps votes header index work time ⊢
  have was := pool
  have able := now.able
  go_keep pool rt.convT _ _ _ 16 8 with q₁ heap₁ ⟨new, object, copy⟩
  replace pool := pool.cons_stores was
    (w := [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 24), (i + 40#64, 4)])
    able (by region) new
  have states' := libs.states.same states.map bytes
  go_run
  have ask : CheckerAt G heap₁ (q₁ 10) d (r 10) := by
    refine ⟨new.ne_zero (by decide), object.toShown, ?_, ?_⟩
    all_goals simp only [readMemory]
  refine leads_askThreshold (T := T) (f := f) (n := n) (F := F id) (d := d) (b := r 10) (i := i)
    (p := p id) (period := period) (threshold := threshold) (l := l) (c := c) libs
    ⟨jumps, votes, header, index, work, time⟩ ?_ ⟨states', states.valid⟩ now pool ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_1 =>
    refine ⟨site, fork, window, two, few, ?_, known, ?_, ?_, ?_, ?_, ?_, free_same free (by region)⟩
    all_goals simp only [↓readPut]
    all_goals first | with_reducible assumption | rfl
  case refine_14 =>
    go_next q₂ heap₂ ⟨state, error, free, ms', c', states', card, pool, fresh'⟩
    go_run
    go_return
    exact ⟨trivial, trivial, free, ms', c', states', card, fresh'⟩
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
