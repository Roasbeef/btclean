import BtcLean.Impl.ISA.RV64.Chain.PeriodCall
import BtcLean.Impl.ISA.RV64.Chain.VotePlace

/-!
  # The maps with btcd's soft fork states in memory

  The index has a lock, and there is one map for each of the six soft forks. A call of
  `deploymentState` takes the lock and adds states to one of the maps.

  Checked claims:
  * `VotePlace.Known.length_le`: a known chain has at most as many blocks as the index.
  * `states_card` and `periodCost_le`: the bounds behind the cost of a call.
  * `MapsAt.same`: only the ranges of the maps and of the lock matter.
  * `MapsAt.renew`: the ranges after a call that has changed one map.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus Go BlockRules

/-- The lock of the index and the maps are in the ranges `ds`. The map of the soft fork `id` is
in the ranges `ms id`. -/
structure MapsAt (G : Program) (W : StateView) (N : VotePlace) (ms : Nat → List (Word × Nat))
    (m : Memory) (ds : List (Word × Nat)) : Prop where
  /-- Nobody has the lock. -/
  free : readLE m (N.i + 40#64) 4 = 0#64
  /-- The maps. -/
  states : ∀ id < 6, ∃ c, StatesAt G W N.T (N.F id) N.period N.threshold m (N.p id) (ms id) c
  /-- The list has the ranges of the lock and of all maps. -/
  list : ∀ s, s ∈ ds ↔ s = (N.i + 40#64, 4) ∨ ∃ id < 6, s ∈ ms id
  /-- The maps do not have the lock. -/
  clear : ∀ id < 6, Away (N.i + 40#64, 4) (ms id)
  /-- Two maps share no bytes. -/
  apart : ∀ id < 6, ∀ j < 6, id ≠ j → ∀ s ∈ ms id, Away s (ms j)

variable {G : Program} {W : StateView} {N : VotePlace} {ms : Nat → List (Word × Nat)}
  {m m' : Memory} {ds new : List (Word × Nat)} {id : Nat} {l : List BlockHeader}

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
theorem states_card {F : SoftFork} {period threshold : Nat} {m : Memory} {p : Word}
    {ms : List (Word × Nat)} {c : Finmap fun _ : List (BitVec 8) => Nat}
    (states : StatesAt G W N.T F period threshold m p ms c) (small : N.Small) :
    c.keys.card ≤ N.size := by
  obtain ⟨K, full, card⟩ := small
  refine (Finset.card_le_card fun b mem => ?_).trans card
  obtain ⟨s, look⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  obtain ⟨H, rfl, some, -⟩ := states.valid b s look
  exact full H some

/-- Fewer periods and fewer states cost less. -/
theorem periodCost_le (mono : Monotone W.total) {x x' y y' : Nat} (one : x ≤ x')
    (two : y ≤ y') : periodCost G W x y ≤ periodCost G W x' y' := by
  have total := mono two
  have total' := mono (Nat.add_le_add two one)
  unfold periodCost
  gcongr

/-- Only the ranges matter. The premise `keeps` says the same about one map. -/
theorem MapsAt.same
    (keeps : ∀ {m m' p ms c}, W.holds m p ms c → (∀ s ∈ ms, Same s m m') → W.holds m' p ms c)
    (h : MapsAt G W N ms m ds)
    (same : ∀ s ∈ ds, Same s m m') : MapsAt G W N ms m' ds :=
  { h with
    free := ((same _ ((h.list _).mpr (.inl rfl))).read .refl).trans h.free
    states := fun id lt => by
      obtain ⟨c, map, valid⟩ := h.states id lt
      exact ⟨c, keeps map fun s mem => same s ((h.list s).mpr (.inr ⟨id, lt, mem⟩)), valid⟩ }

/-- A call has changed the map `id`. The ranges of the other maps have the same bytes. -/
theorem MapsAt.renew
    (keeps : ∀ {m m' p ms c}, W.holds m p ms c → (∀ s ∈ ms, Same s m m') → W.holds m' p ms c)
    (h : MapsAt G W N ms m ds) (lt : id < 6)
    (free : readLE m' (N.i + 40#64) 4 = 0#64)
    (states : ∃ c, StatesAt G W N.T (N.F id) N.period N.threshold m' (N.p id) new c)
    (others : ∀ j < 6, j ≠ id → ∀ s ∈ ms j, Same s m m' ∧ Away s new)
    (clear : Away (N.i + 40#64, 4) new) :
    ∃ ds', MapsAt G W N (Function.update ms id new) m' ds' := by
  have cases_ {motive : Nat → List (Word × Nat) → Prop} (one : motive id new)
      (two : ∀ j < 6, j ≠ id → motive j (ms j)) (j : Nat) (lt : j < 6) :
      motive j (Function.update ms id new j) := by
    by_cases eq : j = id
    · subst eq
      rwa [Function.update_self]
    · rw [Function.update_of_ne eq]
      exact two j lt eq
  refine ⟨(N.i + 40#64, 4) :: (List.range 6).flatMap (Function.update ms id new), free,
    cases_ (motive := fun j rs => ∃ c, StatesAt G W N.T (N.F j) N.period N.threshold m' (N.p j)
      rs c) states fun j lt ne => ?_, fun s => ?_,
    cases_ (motive := fun _ rs => Away (N.i + 40#64, 4) rs) clear fun j lt _ => h.clear j lt,
    fun a la b lb ne => ?_⟩
  · obtain ⟨c, map, valid⟩ := h.states j lt
    exact ⟨c, keeps map fun s mem => (others j lt ne s mem).1, valid⟩
  · simp only [List.mem_cons, List.mem_flatMap, List.mem_range]
  · by_cases one : a = id
    · subst one
      rw [Function.update_self, Function.update_of_ne ne.symm]
      exact fun s mem t two => ((others b lb ne.symm t two).2 s mem).symm
    · rw [Function.update_of_ne one]
      by_cases two : b = id
      · subst two
        rw [Function.update_self]
        exact fun s mem => (others a la one s mem).2
      · rw [Function.update_of_ne two]
        exact h.apart a la b lb ne

end BtcLean.Impl.ISA.RV64.Chain
