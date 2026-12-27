import BtcLean.Impl.ISA.RV64.Chain.BtcdDeploymentState
import BtcLean.Impl.ISA.RV64.Chain.Go.DeploymentStates
import BtcLean.Impl.ISA.RV64.Chain.MapsAt
import BtcLean.Impl.ISA.RV64.Chain.VoteInput

/-!
  # btcd's answers about soft forks on RV64

  The proofs of the functions that ask about a soft fork use a contract. This file proves
  the contract from the code of `deploymentState`.

  Checked claims:
  * `VotePlace.Known.length_le`: a known chain has at most as many blocks as the index.
  * `deploymentStates`: the code of `deploymentState` meets the contract
    `DeploymentStates`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {N : VotePlace}
  {t o g g' a b : Word} {f : List (BitVec 8) → Word} {n : Nat} {l : List BlockHeader}

/-- The maps with the states, and what a call needs. -/
def deploymentView (G : Program) (W : StateView) (N : VotePlace) : DeploymentView where
  holds m ds := ∃ ms, MapsAt G W N ms m ds
  cost := G.fee + periodCost G W (N.size / N.period) N.size
  deep := G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96 + 200 + 72

/-- The index has at most `N.size` blocks. -/
def VotePlace.Small (N : VotePlace) : Prop :=
  ∃ K : Finset (List (BitVec 8)), (∀ H, N.T H ≠ [] → hashKey H ∈ K) ∧ K.card ≤ N.size

/-- The blocks of a known chain have different hashes. -/
private theorem known_nodup (known : N.Known l) : (l.map fun x => hashKey x.hash).Nodup := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    refine List.nodup_cons.mpr ⟨fun mem => ?_, ih fun s y r eq => known (x :: s) y r (by
      rw [eq, List.cons_append])⟩
    obtain ⟨y, mem, eq⟩ := List.mem_map.mp mem
    obtain ⟨s, r, rfl⟩ := List.append_of_mem mem
    have one := known [] x _ rfl
    have two := known (x :: s) y r rfl
    rw [hashKey_injective eq, one] at two
    have := congrArg List.length two
    simp only [List.length_cons, List.length_append] at this
    omega

/-- A known chain has at most as many blocks as the index. -/
theorem VotePlace.Known.length_le (known : N.Known l) (small : N.Small) : l.length ≤ N.size := by
  obtain ⟨K, full, card⟩ := small
  have sub : (l.map fun x => hashKey x.hash).toFinset ⊆ K := fun b mem => by
    obtain ⟨x, one, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    obtain ⟨u, r, eq⟩ := List.append_of_mem one
    exact full _ (by rw [known u x r eq]; exact List.cons_ne_nil _ _)
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (known_nodup known), List.length_map] at this
  omega

/-- A map has at most as many states as the index has blocks. -/
private theorem states_card {F : SoftFork} {period threshold : Nat} {m : Memory} {p : Word}
    {ms : List (Word × Nat)} {c : Finmap fun _ : List (BitVec 8) => Nat}
    (states : StatesAt G W N.T F period threshold m p ms c) (small : N.Small) :
    c.keys.card ≤ N.size := by
  obtain ⟨K, full, card⟩ := small
  refine (Finset.card_le_card fun b mem => ?_).trans card
  obtain ⟨s, look⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  obtain ⟨H, rfl, some, -⟩ := states.valid b s look
  exact full H some

/-- Fewer periods and fewer states cost less. -/
private theorem periodCost_le (mono : Monotone W.total) {x x' y y' : Nat} (one : x ≤ x')
    (two : y ≤ y') : periodCost G W x y ≤ periodCost G W x' y' := by
  have total := mono two
  have total' := mono (Nat.add_le_add two one)
  unfold periodCost
  gcongr

/-- The low byte of the number of a state. -/
private theorem low_state (s : ThresholdState) :
    BitVec.ofNat 64 (stateCode s) &&& 255#64 = 3#64 ↔ s = .active := by
  cases s <;> decide

/-- The code of `deploymentState` answers by the rules for the soft forks. -/
theorem deploymentStates (libs : PeriodLibs G S V W t o g g') (code : VoteInput G S)
    (site : VoteSite G S V N.T b N.i f n) (window : WindowAt G S b N.period N.threshold)
    (forks : DeploymentsAt G S b a N.F N.p) (two : 2 ≤ N.period)
    (few : N.size / N.period < 2 ^ 24) (small : N.Small) :
    DeploymentStates G S (deploymentView G W N) b N.Known N.Active where
  same := fun ⟨ms, maps⟩ same => ⟨ms, maps.same libs.states same⟩
  state := by
    intro r m ds l at_ chain known lt ⟨ms, maps⟩ ready able spill
    subst at_
    have lt : (r 12).toNat < 6 := by omega
    obtain ⟨c, states⟩ := maps.states _ lt
    have lock := (maps.list (N.i + 40#64, 4)).mpr (.inl rfl)
    have mem_ {s : Word × Nat} {j : Nat} (lt : j < 6) (mem : s ∈ ms j) : s ∈ ds :=
      (maps.list s).mpr (.inr ⟨j, lt, mem⟩)
    have apart := ready.separate.1
    have periods : l.length / N.period ≤ N.size / N.period :=
      Nat.div_le_div_right (known.length_le small)
    have cheap := periodCost_le (G := G) libs.states.mono periods (states_card states small)
    have ready' : Ready G S r m [(r 2 + 8#64, 24), (N.i + 40#64, 4)] (ms (r 12).toNat)
        (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96 + 200 + 72)
        (G.fee + periodCost G W (N.size / N.period) N.size) := { ready with
      able := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ready.able _ (.head _), able _ lock⟩
      held := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ready.held _ (.head _), ready.shown _ lock⟩
      shown := fun s mem => ready.shown s (mem_ lt mem)
      separate := ⟨List.forall_mem_cons.mpr ⟨apart _ lock, fun s mem => apart s (mem_ lt mem)⟩,
        maps.clear _ lt, trivial⟩ }
    refine (leads_deploymentState libs (code.code ready.world.still) site window forks two
      (periods.trans_lt few) chain known (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) lt
      maps.free states ready' (Nat.add_le_add_left cheap _) (fun s mem => able s (mem_ lt mem))
      spill).mono fun u back => ?_
    obtain ⟨value, error, free, new, c', states', -, fresh⟩ := back.out
    have away {j : Nat} (lt' : j < 6) (ne : j ≠ (r 12).toNat) {s : Word × Nat} (mem : s ∈ ms j) :
        Away s [(r 2 + 8#64, 24), (N.i + 40#64, 4)] ∧ Away s (ms (r 12).toNat) :=
      ⟨by
        simp only [Away, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
          and_true]
        exact ⟨(apart s (mem_ lt' mem)).symm, (maps.clear j lt' s mem).symm⟩,
        maps.apart j lt' _ lt ne s mem⟩
    have far {s : Word × Nat} (held : Held G (r 2) m s) (clear : Away s (ms (r 12).toNat)) :
        Away s new := fun q one x hit other => by
      obtain ⟨u, two, hit'⟩ := (fresh q one x other).2.2.2 (held x hit).live
      exact clear u two x hit hit'
    have others : ∀ j < 6, j ≠ (r 12).toNat → ∀ s ∈ ms j, Same s m u.mem ∧ Away s new :=
      fun j lt' ne s mem => by
        refine ⟨fun x hit => back.kept x (ready.shown s (mem_ lt' mem) x hit)
          (outside_iff.mpr fun q one other => ?_), far (ready.shown s (mem_ lt' mem))
          (away lt' ne mem).2⟩
        exact (List.mem_append.mp one).elim (fun one => (away lt' ne mem).1 q one x hit other)
          fun one => (away lt' ne mem).2 q one x hit other
    obtain ⟨ds', maps'⟩ := maps.renew libs.states lt free ⟨c', states'⟩ others
      (far (ready.shown _ lock) (maps.clear _ lt))
    have stays {s : Word × Nat} (mem : s ∈ ds) : Fresh G m u.mem ds s := fun x hit =>
      ⟨(able s mem x hit).1, (able s mem x hit).2.1, back.live x (ready.shown s mem x hit).live,
        fun _ => ⟨s, mem, hit⟩⟩
    refine { back with
      kept := fun x safe off => back.kept x safe (outside_iff.mpr fun q one => ?_)
      out := ⟨error, ?_, ds', ⟨_, maps'⟩, fun s mem => ?_⟩ }
    · have all := outside_iff.mp off
      rcases List.mem_append.mp one with one | one
      · rcases List.mem_cons.mp one with rfl | one
        · exact all _ (.head _)
        · exact all q (.tail _ (List.mem_singleton.mp one ▸ lock))
      · exact all q (.tail _ (mem_ lt one))
    · rw [value]
      exact low_state _
    · rcases (maps'.list s).mp mem with rfl | ⟨j, lt', mem⟩
      · exact stays lock
      · by_cases eq : j = (r 12).toNat
        · subst eq
          rw [Function.update_self] at mem
          exact fun x hit => ⟨(fresh s mem x hit).1, (fresh s mem x hit).2.1,
            (fresh s mem x hit).2.2.1, fun live => by
              obtain ⟨q, one, other⟩ := (fresh s mem x hit).2.2.2 live
              exact ⟨q, mem_ lt one, other⟩⟩
        · rw [Function.update_of_ne eq] at mem
          exact stays (mem_ lt' mem)

end BtcLean.Impl.ISA.RV64.Chain
