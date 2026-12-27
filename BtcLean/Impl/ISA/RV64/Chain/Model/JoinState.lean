import BtcLean.Impl.ISA.RV64.Chain.BlocksAt
import BtcLean.Impl.ISA.RV64.Chain.Model.BoxedPage
import BtcLean.Impl.ISA.RV64.Chain.Model.GenesisState
import BtcLean.Impl.ISA.RV64.Chain.Model.JoinPage
import BtcLean.Impl.ISA.RV64.Chain.Model.Ledger

/-!
  # The state of btcd with the genesis block alone

  The page of `joinPage` has the block index and the view of the best chain. Both only have the
  genesis block.

  Checked claims:
  * `join_blocks`: the page is a state between two calls of maybeAcceptBlock.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go Wide

/-- The storage of the best chain. -/
def joinStore : BestStore where
  array := 0x0f800260#64
  room := 1
  status := [(0x0f800170#64, 1)]
  dirty := ∅
  marks := [(0x0f800268#64, 8)]
  coins := []

/-- The storage of the map. -/
def joinMap : List (Word × Nat) := [(0x0f800270#64, 16), (0x0f800280#64, 48)]

/-- The state of the coins. The database only has the genesis block. -/
def joinCoins (D : Ledger) : CoinState where
  chain := []
  ahead := none
  view := none
  inputs := none
  count := 1
  stored := Function.update (fun _ => none) D.params.genesis.header.hash (some D.params.genesis)
  blocks _ _ _ := False
  spent _ _ := False

variable {serve : Word → State → State} {D : Ledger} {S : Given} {m : Memory} {x : Word}
  {bs : List BtcLean.Block} {e msg txs n s c : Nat} {new : Hash256}

/-- The database has the genesis block. -/
theorem joinCoins_self : (joinCoins D).stored D.params.genesis.header.hash =
    some D.params.genesis := by
  dsimp only [joinCoins]
  rw [Function.update_self]

/-- It has no other block. -/
theorem joinCoins_ne {H : Hash256} (ne : H ≠ D.params.genesis.header.hash) :
    (joinCoins D).stored H = none := by
  dsimp only [joinCoins]
  rw [Function.update_of_ne ne]

/-- The index has no other chain. -/
private theorem join_nil {ks : List (Word × Nat)} {g : Word}
    (known : KnownAt (program serve) (ledger D) S ks (joinCoins D).stored g x bs) : bs = [] := by
  cases bs with
  | nil => rfl
  | cons B l =>
    have one := known.block 0 B rfl
    exact nomatch (joinCoins_ne one.start).symm.trans one.stored

/-- The page is a state between two calls. -/
theorem join_blocks (page : Holds ⟨fun _ => True, m⟩ 0x0f800000
      (joinPage e D.pow D.params.genesis.header msg txs n new s c))
    (root : D.stored D.params.genesis.header.hash = some D.params.genesis)
    (bits : (D.pow.deriveTarget D.params.genesis.header.bits).isSome)
    (fixed : D.pow.noRetargeting = true →
      D.params.genesis.header.bits = D.pow.powLimitCompact) :
    valueIn m [0x0f800280#64] (hashKey D.params.genesis.header.hash) = 0x0f800100#64 ∧
      BlocksAt (program serve) indexMaps (ledger D) (S.keep m joinInputs) m 0x0f800000#64
        0x0f800200#64 0x0f800240#64 joinStore 0x0f800100#64 (joinCoins D) (fun _ => 3#64)
        (valueIn m [0x0f800280#64]) (genesisTree (headerParams D.pow D.params)) joinMap 1 := by
  set P := headerParams D.pow D.params with P_
  obtain ⟨chain, status⟩ := page.joinNode (serve := serve) S
  obtain ⟨table, lock, ⟨map, set_⟩, free, view, array, none, ⟨first, zero⟩, key, last, node⟩ :=
    page.joinIndex
  have here {k n al : Nat} (step : k % al = 0) (fit : 8 % al = 0) (le : k + n ≤ 0x1000) :
      Owned access.readable access.writable al (BitVec.ofNat 64 (0x0f800000 + k), n) :=
    far_owned step fit le
  have value (H : Hash256) : valueIn m [0x0f800280#64] (hashKey H) =
      if H = P.genesis.hash then 0x0f800100#64 else 0#64 := by
    have key : keyAt m 0x0f800280#64 32 = hashKey P.genesis.hash := key
    have node : readLE m (0x0f800280#64 + 40#64) 8 = 0x0f800100#64 := node
    simp only [valueIn, key, node]
    exact if_congr ⟨fun eq => (hashKey_injective eq).symm, fun eq => eq ▸ rfl⟩ rfl rfl
  have self : genesisTree P P.genesis.hash = [P.genesis] := growTree_self
  have known : valueIn m [0x0f800280#64] (hashKey P.genesis.hash) = 0x0f800100#64 :=
    (value _).trans (ite_eq_left rfl)
  have some (H : Hash256) (ne : genesisTree P H ≠ []) : H = P.genesis.hash :=
    (genesisTree_cases P H).elim And.left fun h => absurd h.2 ne
  have stored (H : Hash256) : (joinCoins D).stored H ≠ Option.none ↔ H = P.genesis.hash := by
    by_cases eq : H = P.genesis.hash
    · subst eq
      exact ⟨fun _ => rfl, fun _ none => nomatch joinCoins_self.symm.trans none⟩
    · exact ⟨fun ne => absurd (joinCoins_ne eq) ne, fun one => absurd one eq⟩
  have start : KnownAt (program serve) (ledger D) (S.keep m joinInputs) joinStore.status
      (joinCoins D).stored 0x0f800100#64 0x0f800100#64 [] := {
    chain := chain
    base := rfl
    status := fun j le => by
      obtain rfl : j = 0 := Nat.le_zero.mp le
      exact .head _
    block := fun j B at_ => by cases at_ }
  refine ⟨known, ?index, ⟨?holds, show 0 < 1 by decide, fun _ _ _ => False.elim⟩, rfl,
    keep_within (by simp [joinInputs]), ?nodes, ?off, ?far, ?tree, ?choice⟩
  case holds =>
    intro h B at_
    obtain rfl := (stored h).mp (by rw [at_]; exact Option.some_ne_none B)
    exact root.trans (joinCoins_self.symm.trans at_)
  case index =>
    have at_ : ViewIn (program serve) (S.keep m joinInputs) m 0x0f800240#64 0x0f800260#64
        0x0f800100#64 1 [D.params.genesis.header] := by
      refine ⟨chain, view.1, view.2.1, view.2.2, le_rfl, fun k lt => ?_⟩
      obtain rfl : k = 0 := Nat.lt_one_iff.mp lt
      exact array
    refine ⟨lock, free, ?marks, nofun, at_, nofun,
      here (k := 0x260) (n := 8) (by decide) (by decide) (by decide), ?bytes, ?status, ?single,
      ?apart, ?apart₁, ?apart₂, ?away⟩
    case marks =>
      rw [show 0x0f800200#64 + 56#64 = 0x0f800238#64 from rfl, set_]
      exact ⟨by decide, (here (k := 0x268) (n := 8) (by decide) (by decide) (by decide)).toShown,
        ⟨_, .head _, .refl⟩, [], none, rfl⟩
    case status =>
      intro a mem
      simp only [joinStore, List.mem_singleton, Prod.mk.injEq, and_true] at mem
      rw [mem]
      exact status
    all_goals
      simp only [joinStore, BestStore.ranges, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      repeat' apply And.intro
      all_goals first
        | exact far_off (n := 824) (by decide) (by region)
        | region
        | exact fun ne => absurd rfl ne
        | exact here (k := 0x170) (by decide) (by decide) (by decide)
  case nodes =>
    have at_ : (S.keep m joinInputs).data (0x0f800200#64 + 48#64) = 0x0f800270#64 := map
    rw [at_]
    refine ⟨(here (k := 0x270) (n := 16) (by decide) (by decide) (by decide)).toShown,
      ⟨_, .head _, .refl⟩, zero, [0x0f800280#64], ⟨first, by decide, ?_, last⟩, le_rfl, rfl⟩
    exact ⟨(here (k := 0x280) (n := 48) (by decide) (by decide) (by decide)).toShown,
      ⟨_, .tail _ (.head _), first_part (by decide)⟩,
      ⟨_, .tail _ (.head _), part_at (i := 40) (by decide) (by decide)⟩, by region⟩
  case off =>
    simp only [joinMap, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨far_off (n := 824) (by decide) (by region), far_off (n := 824) (by decide) (by region)⟩
  case far =>
    simp only [joinMap, joinStore, BestStore.ranges, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by region, by region⟩
  case tree =>
    exact {
      chain := fun H => by
        rw [value]
        rcases genesisTree_cases P H with ⟨at_, one⟩ | ⟨ne, none⟩
        · rw [one, ite_eq_left at_]
          exact chain
        · rw [none, ite_eq_right ne]
          rfl
      link := fun H x y l eq => by
        have := genesisTree_length (P := P) (H := H)
        rw [eq] at this
        simp at this
      heads := genesisTree_tree bits fixed
      status := fun H ne => by
        rw [value, ite_eq_left (some H ne)]
        exact .head _
      only := fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨P.genesis.hash, by rw [self]; exact List.cons_ne_nil _ _, by rw [known]; rfl⟩
      root := (stored _).mpr rfl
      known := fun H one => by
        obtain rfl := (stored H).mp one
        refine ⟨[], ?_, self⟩
        rw [show firstHash (ledger D) = P.genesis.hash from rfl, known]
        exact start
      data := fun H ne => ⟨fun _ => (stored H).mpr (some H ne), fun _ => by decide⟩
      plain := fun H ne none => absurd none ((stored H).mpr (some H ne)) }
  case choice =>
    rw [show firstHash (ledger D) = P.genesis.hash from rfl, known]
    exact {
      tip := start
      root := joinCoins_self
      valid := fun j B at_ => by cases at_
      checked := fun x B bs known => nomatch join_nil known
      failed := fun x bs known bad => absurd rfl bad
      most := fun x bs known _ more => by
        rw [join_nil known] at more
        exact absurd more (lt_irrefl _) }

end BtcLean.Impl.ISA.RV64.Chain.Model
