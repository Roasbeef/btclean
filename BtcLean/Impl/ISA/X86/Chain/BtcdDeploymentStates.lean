import BtcLean.Impl.ISA.RV64.Chain.MapsAt
import BtcLean.Impl.ISA.X86.Chain.BtcdDeploymentState
import BtcLean.Impl.ISA.X86.Chain.Go.DeploymentStates
import BtcLean.Impl.ISA.X86.Chain.VoteInput

/-!
  # btcd's answers about soft forks on x86-64

  The proofs of the functions that ask about a soft fork use a contract. This file proves
  the contract from the code of `deploymentState` and of `thresholdState`, given that
  `thresholdStateTransition` answers right.

  Checked claims:
  * `deploymentStates`: the code of `deploymentState` meets the contract
    `DeploymentStates`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go
  (Able DeploymentView Fresh Given Held IndexView StateView WindowAt)
open BtcLean.Impl.ISA.RV64.Chain
  (MapsAt VotePlace VoteSite free_same periodCost periodCost_le states_card)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {N : VotePlace} {a b : Word}
  {f : List (BitVec 8) → Word} {n : Nat} {t o j : Word}

/-- The maps with the states, and what a call needs. -/
def deploymentView (G : Program) (W : StateView) (N : VotePlace) : DeploymentView where
  holds m ds := ∃ ms, MapsAt G.base W N ms m ds
  cost := G.fee + periodCost G.base W (N.size / N.period) N.size
  deep := G.deep + 1360

/-- The low byte of the number of a state. -/
private theorem low_byte (s : BtcLean.Consensus.ThresholdState) :
    (BitVec.ofNat 64 (stateCode s)).setWidth 8 = 3#8 ↔ s = .active := by
  cases s <;> decide

/-- The code of `deploymentState` answers by the rules for the soft forks. The premise `step`
is about `thresholdStateTransition`. -/
theorem deploymentStates (libs : PeriodLibs G S V W t o j)
    (step : ∀ id < 6, ∀ l, ThresholdStep G V N.T f n (N.F id) N.i N.period N.threshold l)
    (mono : Monotone W.total) (code : VoteInput G S) (site : VoteSite G.base S V N.T b N.i f n)
    (window : WindowAt G.base S b N.period N.threshold)
    (forks : DeploymentsAt G S b a N.F N.p) (two : 2 ≤ N.period)
    (few : N.size / N.period < 2 ^ 24) (small : N.Small) :
    DeploymentStates G S (deploymentView G W N) b N.Known N.Active where
  same := fun ⟨ms, maps⟩ same =>
    ⟨ms, maps.same (fun h same => libs.states.same h same) same⟩
  state := by
    intro r g m fs ds l at_ chain known lt ⟨ms, maps⟩ ready able apart spill
    subst at_
    have lt : (r 1).toNat < 6 := by omega
    have keeps {m m' p ms c} (h : W.holds m p ms c) (same : ∀ s ∈ ms, Same s m m') :
        W.holds m' p ms c := libs.states.same h same
    obtain ⟨c, states⟩ := maps.states _ lt
    have lock := (maps.list (N.i + 40#64, 4)).mpr (.inl rfl)
    have mem_ {s : Word × Nat} {j : Nat} (lt : j < 6) (mem : s ∈ ms j) : s ∈ ds :=
      (maps.list s).mpr (.inr ⟨j, lt, mem⟩)
    have off := ready.separate.1
    have periods : l.length / N.period ≤ N.size / N.period :=
      Nat.div_le_div_right (known.length_le small)
    have cheap := periodCost_le (G := G.base) mono periods (states_card states small)
    have ready' : Ready G S r m [(r 4 + 8#64, 24), (N.i + 40#64, 4)] (ms (r 1).toNat)
        (G.deep + 1360) (G.fee + periodCost G.base W (N.size / N.period) N.size) := { ready with
      clear := by
        simp only [Away, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
          and_true]
        exact ⟨ready.clear _ (.head _), (apart _ lock _ (.head _)).symm⟩
      able := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ready.able _ (.head _), able _ lock⟩
      held := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ready.held _ (.head _), ready.shown _ lock⟩
      shown := fun s mem => ready.shown s (mem_ lt mem)
      separate := ⟨List.forall_mem_cons.mpr ⟨off _ lock, fun s mem => off s (mem_ lt mem)⟩,
        maps.clear _ lt, trivial⟩ }
    refine (leads_deploymentState libs (fun lt => step _ lt l) (code.code ready.world.still) site
      window forks two (periods.trans_lt few) chain known
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) lt maps.free states ready'
      (Nat.add_le_add_left cheap _) (fun s mem => able s (mem_ lt mem))
      (fun s mem => apart s (mem_ lt mem)) spill).mono fun u back => ?_
    obtain ⟨value, error, free, new, c', states', -, fresh⟩ := back.out
    have away {j : Nat} (lt' : j < 6) (ne : j ≠ (r 1).toNat) {s : Word × Nat} (mem : s ∈ ms j) :
        Away s [(r 4 + 8#64, 24), (N.i + 40#64, 4)] ∧ Away s (ms (r 1).toNat) :=
      ⟨by
        simp only [Away, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
          and_true]
        exact ⟨(off s (mem_ lt' mem)).symm, (maps.clear j lt' s mem).symm⟩,
        maps.apart j lt' _ lt ne s mem⟩
    have far {s : Word × Nat} (held : Held G.base (r 4) m s)
        (clear : Away s (ms (r 1).toNat)) : Away s new := fun q one x hit other => by
      obtain ⟨u, two, hit'⟩ := (fresh q one x other).2.2.2 (held x hit).live
      exact clear u two x hit hit'
    have others : ∀ j < 6, j ≠ (r 1).toNat → ∀ s ∈ ms j, Same s m u.mem ∧ Away s new :=
      fun j lt' ne s mem => by
        refine ⟨fun x hit => back.kept x (ready.shown s (mem_ lt' mem) x hit)
          (outside_iff.mpr fun q one other => ?_), far (ready.shown s (mem_ lt' mem))
          (away lt' ne mem).2⟩
        exact (List.mem_append.mp one).elim (fun one => (away lt' ne mem).1 q one x hit other)
          fun one => (away lt' ne mem).2 q one x hit other
    obtain ⟨ds', maps'⟩ := maps.renew keeps lt free ⟨c', states'⟩ others
      (far (ready.shown _ lock) (maps.clear _ lt))
    have stays {s : Word × Nat} (mem : s ∈ ds) : Fresh G.base m u.mem ds s := fun x hit =>
      ⟨(able s mem x hit).1, (able s mem x hit).2.1, back.live x (ready.shown s mem x hit).live,
        fun _ => ⟨s, mem, hit⟩⟩
    refine { back with
      kept := fun x safe out => back.kept x safe (outside_iff.mpr fun q one => ?_)
      out := ⟨error, ?_, ds', ⟨_, maps'⟩, fun s mem => ?_⟩ }
    · have all := outside_iff.mp out
      rcases List.mem_append.mp one with one | one
      · rcases List.mem_cons.mp one with rfl | one
        · exact all _ (.head _)
        · exact all q (.tail _ (List.mem_singleton.mp one ▸ lock))
      · exact all q (.tail _ (mem_ lt one))
    · rw [value]
      exact low_byte _
    · rcases (maps'.list s).mp mem with rfl | ⟨j, lt', mem⟩
      · exact stays lock
      · by_cases eq : j = (r 1).toNat
        · subst eq
          rw [Function.update_self] at mem
          exact fun x hit => ⟨(fresh s mem x hit).1, (fresh s mem x hit).2.1,
            (fresh s mem x hit).2.2.1, fun live => by
              obtain ⟨q, one, other⟩ := (fresh s mem x hit).2.2.2 live
              exact ⟨q, mem_ lt one, other⟩⟩
        · rw [Function.update_of_ne eq] at mem
          exact stays (mem_ lt' mem)

end BtcLean.Impl.ISA.X86.Chain
