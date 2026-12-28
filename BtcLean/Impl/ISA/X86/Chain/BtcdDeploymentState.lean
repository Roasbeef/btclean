import BtcLean.Impl.ISA.RV64.Chain.Go.ViewAt
import BtcLean.Impl.ISA.RV64.Chain.StatesAt
import BtcLean.Impl.ISA.X86.Chain.Go.DeploymentsAt
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic
import BtcLean.Impl.ISA.X86.Chain.ThresholdAsk
import BtcLean.Impl.ISA.X86.Chain.VoteCode
import BtcLean.Impl.ISA.X86.Chain.VoteLibs
import BtcLean.Impl.ISA.X86.Chain.VoteSite

/-!
  # The answer of btcd about a soft fork on x86-64

  `deploymentState` finds the parameters and the map of the soft fork with a number, and
  asks `thresholdState` about them.

  Checked claims:
  * `leads_deploymentState`: the function returns the state of the fork by the rules of
    btcd, given that `thresholdStateTransition` answers right.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Able ChainAt CheckerAt Fresh Given IndexView StateView WindowAt word_part word_shown)
open BtcLean.Impl.ISA.RV64.Chain (StatesAt VoteSite periodCost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {a i : Word}
  {T : Hash256 → List BlockHeader} {f : List (BitVec 8) → Word} {n period threshold cost id : Nat}
  {F : Nat → SoftFork} {p : Nat → Word} {l : List BlockHeader} {old : List (Word × Nat)}
  {r : Nat → Word} {m : Memory} {c : Finmap fun _ : List (BitVec 8) => Nat} {g : Flags}
  {fs t o j : Word}

set_option maxRecDepth 65536 in
/-- `deploymentState` returns the state of the fork `id` for the block behind the chain
`l`. -/
theorem leads_deploymentState (libs : PeriodLibs G S V W t o j)
    (step : id < 6 → ThresholdStep G V T f n (F id) i period threshold l)
    (code : VoteCode G m) (site : VoteSite G.base S V T (r 0) i f n)
    (window : WindowAt G.base S (r 0) period threshold)
    (forks : DeploymentsAt G S (r 0) a F p) (two : 2 ≤ period)
    (few : l.length / period < 2 ^ 24) (chain : ChainAt G.base S (r 3) l)
    (known : ∀ s x t, l = s ++ x :: t → T x.hash = x :: t) (number : r 1 = BitVec.ofNat 64 id)
    (lt : id < 6) (free : readLE m (i + 40#64) 4 = 0#64)
    (states : StatesAt G.base W T (F id) period threshold m (p id) old c)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (i + 40#64, 4)] old (G.deep + 1360) cost)
    (cheap : G.fee + periodCost G.base W (l.length / period) c.keys.card ≤ cost)
    (able : ∀ s ∈ old, Able G.base S s) (apart : ∀ s ∈ old, Away s [(r 4, 8)])
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24)) :
    Leads G.p G.lib ⟨btcdAMD64DeploymentStateBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64DeploymentStateBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 24), (i + 40#64, 4)] ++ old) cost fun q heap =>
          q 0 = BitVec.ofNat 64 (stateCode ((F id).state period threshold l)) ∧ q 3 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64 ∧
          ∃ ms c', StatesAt G.base W T (F id) period threshold heap (p id) ms c' ∧
            c'.keys.card ≤ c.keys.card + l.length / period ∧
            ∀ s ∈ ms, Fresh G.base m heap old s) := by
  obtain ⟨votes, header, index, work, time⟩ := code
  have rt := libs.libs.rt
  have lock := site.lock
  have shown₁ : Shown (reads G.p) 8 (r 0 + 48#64, 8) := window.shown
  have own₁ := window.own
  have shown₂ := forks.first
  have shown₃ := forks.shown
  have own₃ := forks.own
  have place := forks.place
  have size := forks.size
  have pool := ready.pool (l := []) able apart (n := 80) (by omega) rfl
  have ready' := ready.known (l := [])
  clear ready able apart
  xgo_start 72
  replace now := now.widen (hs := old)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  have value : (BitVec.setWidth 32 (BitVec.ofNat 64 id)).toNat = id := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [value, ite_eq_right (by omega)]
  xgo_run
  rw [value, ite_eq_right (by omega)]
  xgo_run
  rw [value, ite_eq_right (by omega)]
  have wide : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 id)) =
      BitVec.ofNat 64 id := by interval_cases id <;> rfl
  have entry : readLE S.start (r 0 + 48#64) 8 +
      ((BitVec.ofNat 64 id + BitVec.ofNat 64 id <<< 1) <<< 4 + 232#64) =
      readLE S.start (r 0 + 48#64) 8 + 232#64 + BitVec.ofNat 64 (48 * id) := by
    have : (BitVec.ofNat 64 id + BitVec.ofNat 64 id <<< 1) <<< 4 =
        BitVec.ofNat 64 (48 * id) := by interval_cases id <;> rfl
    rw [this, BitVec.add_comm (BitVec.ofNat 64 (48 * id)), BitVec.add_assoc]
  rw [wide, entry]
  have fork := forks.fork id lt
  generalize readLE S.start (r 0 + 48#64) 8 + 232#64 + BitVec.ofNat 64 (48 * id) = d at fork ⊢
  have shift : BitVec.ofNat 64 id <<< 3 = BitVec.ofNat 64 (8 * id) := by
    interval_cases id <;> rfl
  have cell := word_shown forks.cells lt
  have cell' := forks.cells'.part (word_part (n := 6) a lt)
  have map := forks.map id lt
  have type : Within S.I (0xa85080#64, 48) := libs.libs.votes.asked.own
  have width : readLE S.start 0xa85080#64 8 = 16#64 :=
    libs.libs.votes.asked.read 0 8 16 (by decide)
  xgo_run
  rw [shift] at votes header index work time ⊢
  generalize a + BitVec.ofNat 64 (8 * id) = e at cell cell' map votes header index work time ⊢
  have was := pool
  have able := now.able
  xgo_keep pool rt.convT _ _ _ _ _ 16 8 with q₁ heap₁ ⟨new, object, copy⟩
  have kept := ‹BtcLean.Impl.ISA.RV64.Wide.Keeps savedGo q₁ _›
  replace pool := pool.cons_stores was
    (w := [(r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 24), (i + 40#64, 4)])
    able (by region) new
  xgo_run
  have ask : CheckerAt G.base (Btcd.RiscV.storeLE 8 heap₁ (r 4 + 18446744073709551536#64)
      8127557#64) (q₁ 0) d (r 0) := by
    refine ⟨new.ne_zero (by decide), object.toShown, ?_, ?_⟩
    all_goals simp only [readMemory]
  have states' := libs.states.same states.map bytes
  generalize pushed : Btcd.RiscV.storeLE 8 heap₁ (r 4 + 18446744073709551536#64) 8127557#64 =
    m₂ at ask ⊢
  generalize entered : put (put (put (put (put (put q₁ 7 (q₁ 0)) 6 e) 4
    (r 4 + 18446744073709551536#64)) 3 (r 3)) 1 11625552#64) 0 (r 0) = q₂
  have at14 : q₁ 14 = G.thread := by
    rw [kept 14 (by decide)]; simp only [↓readPut]
  have at46 : q₁ 46 = 0#64 := by
    rw [kept 46 (by decide)]; simp only [↓readPut]
  have at47 : q₁ 47 = 0#64 := by
    rw [kept 47 (by decide)]; simp only [↓readPut]
  have push : Changes [(r 4 + 18446744073709551536#64, 80)] heap₁ m₂ := by
    rw [← pushed]; region
  have same := pool.same (by region) push
  have far := ‹Away (q₁ 0, 16) _›
  have was₁ : Forward q₁ := ‹Forward q₁›
  apply leads_askThreshold libs (step lt) (now := now) (pool := pool) (d := d) (b := r 0) (c := c)
  case call =>
    subst entered
    refine ⟨site, fork, window, two, few, ?_, known, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [↓readPut]
    · exact chain
    · rfl
    · exact ask
    · exact cell
    · exact cell'
    · exact map
    · exact BtcLean.Impl.ISA.RV64.Chain.free_same free (by region)
  case states => exact ⟨libs.states.same states' same, states.valid⟩
  case stores => exact push.mono (by simp)
  case code =>
    rw [← pushed]
    exact ⟨votes, header, index, work, time⟩
  case home =>
    intro u one
    obtain rfl := List.mem_singleton.mp one
    refine ⟨(r 4 + 18446744073709551536#64, 80), .tail _ (.head _), ?_⟩
    subst entered
    try simp only [↓readPut]
    region
  case link => rw [← pushed]; xgo_side
  case high => exact below
  case forward => subst entered; simp only [Forward, ↓readPut]; exact was₁
  case deep => exact le_rfl
  case cheap => omega
  case separate =>
    subst entered
    simp only [↓readPut]
    refine ⟨away_cons ?_ (away_cons ?_ fun _ mem => (nomatch mem)),
      away_cons ?_ fun _ mem => (nomatch mem), trivial⟩
    · region
    · exact Apart.mono (far _ (.head _)).symm (by region)
    · exact (far _ (.tail _ (.tail _ (.head _)))).symm
  case next =>
    intro q g' heap top kept₂ forward₂ was₂ after stills spares₂ out frozen
    obtain ⟨state, error, unlocked, ms', c', states'', card, pool', fresh'⟩ := out
    subst entered
    simp only [↓readPut] at top kept₂ ⊢
    have back : readLE m₂ (r 4 + 18446744073709551536#64) 8 = 8127557#64 := by
      rw [← pushed]; simp only [readMemory]
    rw [back]
    rw [pushed] at votes header index work time
    x_transport frozen
    xgo_run
    have saved : readLE m₂ (r 4 + 18446744073709551608#64) 8 = r 5 := by
      rw [← pushed]; simp only [readMemory]
    rw [saved]
    have now := after
    xgo_return
    exact ⟨trivial, trivial, unlocked, ms', c', states'', card, fresh'⟩
  all_goals subst entered
  all_goals try simp only [↓readPut]
  all_goals region

end BtcLean.Impl.ISA.X86.Chain
