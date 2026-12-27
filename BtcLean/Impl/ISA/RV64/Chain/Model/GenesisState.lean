import BtcLean.Impl.ISA.RV64.Chain.HeaderChoice
import BtcLean.Impl.ISA.RV64.Chain.HeadersAt
import BtcLean.Impl.ISA.RV64.Chain.Model.HeaderPage
import BtcLean.Impl.ISA.RV64.Chain.Model.Library

/-!
  # The state of a header chain that only has the genesis block

  Checked claims:
  * `genesisTree_tree` and `genesisTree_choice`: the genesis block alone is a tree
    of headers, and its chain is the preferred one.
  * `page_range`: the ranges around the BlockChain are free memory.
  * `genesis_headers`: the page of `pageBytes` is the state that
    maybeAcceptBlockHeader expects.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Go Wide

/-- The tree with the genesis block alone. -/
def genesisTree (P : HeaderChainParams) : Hash256 → List BlockHeader :=
  growTree (fun _ => []) P.genesis

variable {P : HeaderChainParams} {H : Hash256}

/-- Its chains. -/
theorem genesisTree_cases (P : HeaderChainParams) (H : Hash256) :
    H = P.genesis.hash ∧ genesisTree P H = [P.genesis] ∨
      H ≠ P.genesis.hash ∧ genesisTree P H = [] := by
  by_cases eq : H = P.genesis.hash
  · exact .inl ⟨eq, by rw [eq, genesisTree, growTree_self]⟩
  · exact .inr ⟨eq, growTree_of_ne eq⟩

/-- They have at most one block. -/
theorem genesisTree_length : (genesisTree P H).length ≤ 1 := by
  rcases genesisTree_cases P H with ⟨-, eq⟩ | ⟨-, eq⟩ <;> simp [eq]

/-- It is a tree of headers. -/
theorem genesisTree_tree (bits : (P.pow.deriveTarget P.genesis.bits).isSome)
    (fixed : P.pow.noRetargeting = true → P.genesis.bits = P.pow.powLimitCompact) :
    HeaderTree P (genesisTree P) := by
  constructor
  · intro H x l eq
    rcases genesisTree_cases P H with ⟨at_, one⟩ | ⟨-, none⟩
    · obtain ⟨rfl, -⟩ := List.cons.inj (one.symm.trans eq)
      exact at_.symm
    · cases none.symm.trans eq
  · intro H x y l eq
    have := genesisTree_length (P := P) (H := H)
    rw [eq] at this
    simp at this
  · intro H x eq
    rcases genesisTree_cases P H with ⟨-, one⟩ | ⟨-, none⟩
    · exact (List.cons.inj (one.symm.trans eq)).1.symm
    · cases none.symm.trans eq
  · intro H x mem
    rcases genesisTree_cases P H with ⟨-, one⟩ | ⟨-, none⟩
    · rw [one] at mem
      rwa [List.mem_singleton.mp mem]
    · rw [none] at mem
      cases mem
  · intro same H x mem
    rcases genesisTree_cases P H with ⟨-, one⟩ | ⟨-, none⟩
    · rw [one] at mem
      rw [List.mem_singleton.mp mem]
      exact fixed same
    · rw [none] at mem
      cases mem

/-- The chain of the genesis block is the preferred one. -/
theorem genesisTree_choice {status : Hash256 → Word} {pending : Hash256 → Prop}
    (none : ∀ K, ¬pending K) : HeaderChoice P (genesisTree P) status pending P.genesis.hash := by
  have one {K} (some : genesisTree P K ≠ []) : genesisTree P K = [P.genesis] :=
    (genesisTree_cases P K).elim And.right fun h => absurd h.2 some
  have self : genesisTree P P.genesis.hash = [P.genesis] := growTree_self
  have valid : ValidHeaderChain P [P.genesis] := rfl
  refine ⟨fun K some => by rwa [one some], ⟨⟨_, by simp [self], rfl⟩, by rwa [self], ?_⟩,
    fun K _ wait => absurd wait (none K)⟩
  rintro _ ⟨K, some, rfl⟩ -
  rw [one some, self]

/-- Where the page has its objects. -/
noncomputable def genesisStore (m : Memory) (b : Word) : HeaderStore where
  node := valueIn m [b + 368#64]
  count := 1
  map := [(b + 352#64, 16), (b + 368#64, 48)]
  dirty := ∅
  marks := [(b + 416#64, 8)]
  array := b + 424#64
  room := 1

variable {S : Given} {m : Memory} {a b : Word}

/-- The program may write each range near the BlockChain, and it is not on the
stack. -/
theorem page_range {k n : Nat} (low : b.toNat + 432 ≤ 0x10000000) (even : b.toNat % 8 = 0)
    (high : 0x0f001000 ≤ b.toNat) (le : k + n ≤ 432) (step : k % 8 = 0) :
    Owned simple.p.readable simple.p.writable 8 (b + BitVec.ofNat 64 k, n) ∧
      Off simple (b + BitVec.ofNat 64 k, n) := by
  have at_ : (b + BitVec.ofNat 64 k).toNat = b.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨⟨by dsimp only; omega, by dsimp only; omega, fun _ _ => trivial⟩, by dsimp only; omega,
    fun i lt => ?_⟩, fun x hit => .inl ?_⟩
  · change 0x0f001000 ≤ (b + BitVec.ofNat 64 k + BitVec.ofNat 64 i).toNat
    dsimp only at lt
    rw [BitVec.toNat_add, at_, BitVec.toNat_ofNat]
    omega
  · have hit : (x - (b + BitVec.ofNat 64 k)).toNat < n := hit
    change x.toNat < 0x20000000
    rw [BitVec.toNat_sub, at_] at hit
    omega

/-- The page is the state before the first header. -/
theorem genesis_headers (page : PageFields ⟨fun _ => True, m⟩ b a P.genesis.hash)
    (chain : ChainAt simple S a [P.genesis]) (status : Within S.I (a + 112#64, 1))
    (start : S.start = m) (own : Within S.I (b + 304#64, 8)) (tree : HeaderTree P (genesisTree P))
    (low : b.toNat + 432 ≤ 0x10000000) (even : b.toNat % 8 = 0) (high : 0x0f001000 ≤ b.toNat) :
    HeadersAt simple indexMaps P S m (b + 256#64) (b + 320#64) (genesisStore m b) (genesisTree P)
      P.genesis.hash := by
  have value (H : Hash256) : valueIn m [b + 368#64] (hashKey H) =
      if H = P.genesis.hash then a else 0#64 := by
    have key : keyAt m (b + 368#64) 32 = hashKey P.genesis.hash := page.key
    have node : readLE m (b + 408#64) 8 = a := page.value
    simp only [valueIn, key, BitVec.add_assoc, BitVec.reduceAdd, node]
    exact if_congr ⟨fun eq => (hashKey_injective eq).symm, fun eq => eq ▸ rfl⟩ rfl rfl
  have self : genesisTree P P.genesis.hash = [P.genesis] := growTree_self
  have known : valueIn m [b + 368#64] (hashKey P.genesis.hash) = a :=
    (value _).trans (ite_eq_left rfl)
  have object {k n : Nat} := page_range (b := b) (k := k) (n := n) low even high
  have some {k : Nat} (le : k ≤ 432) : b + BitVec.ofNat 64 k ≠ 0#64 := fun eq => by
    have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  have map := page.map
  have first := page.first
  have last := page.last
  have set := page.set
  have none := page.none
  have array := page.array
  have size := page.size
  have node := page.node
  have entry : Entry [(b + 352#64, 16), (b + 368#64, 48)] (b + 352#64, 16) (b + 368#64) :=
    ⟨(object (k := 368) (by decide) rfl).1.toShown, ⟨_, .tail _ (.head _), first_part (by decide)⟩,
      ⟨_, .tail _ (.head _), part_at (i := 40) (by decide) (by decide)⟩, by region⟩
  constructor
  · obtain ⟨one, two, three⟩ := page.lock
    refine ⟨?_, ?_, ?_⟩ <;> simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · exact one
    · exact two
    · exact three
  · exact page.free
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact own
  · simp only [start, BitVec.add_assoc, BitVec.reduceAdd]
    rw [show readLE m (b + 304#64) 8 = _ from map]
    refine ⟨(object (k := 352) (by decide) rfl).1.toShown, ⟨_, .head _, fun _ => id⟩, ?_,
      [b + 368#64], ⟨first.1, ?_, entry, ?_⟩, le_rfl, rfl⟩
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact first.2
    · exact some (k := 368) (by decide)
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact last
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [show readLE m (b + 312#64) 8 = _ from set]
    exact ⟨some (k := 416) (by decide), (object (k := 416) (by decide) rfl).1.toShown,
      ⟨_, .head _, fun _ => id⟩, [], none, rfl⟩
  · exact fun _ mem => absurd mem (Finset.notMem_empty _)
  · constructor
    · intro H
      change ChainAt simple S (valueIn m [b + 368#64] (hashKey H)) _
      rw [value]
      rcases genesisTree_cases P H with ⟨at_, one⟩ | ⟨ne, none⟩
      · rw [one, ite_eq_left at_]
        exact chain
      · rw [none, ite_eq_right ne]
        rfl
    · intro H some
      change Within S.I (valueIn m [b + 368#64] (hashKey H) + 112#64, 1)
      rw [value, ite_eq_left ((genesisTree_cases P H).elim And.left fun h => absurd h.2 some)]
      exact status
    · intro H x y l eq
      have := genesisTree_length (P := P) (H := H)
      rw [eq] at this
      simp at this
  · exact tree
  · change ViewIn simple S m _ (b + 424#64) (valueIn m [b + 368#64] (hashKey P.genesis.hash)) 1 _
    rw [known, self]
    refine ⟨chain, ?_, ?_, ?_, le_rfl, fun k lt => ?_⟩
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact array
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact size.1
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact size.2
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp lt
      rw [Nat.mul_zero, BitVec.add_zero]
      exact node
  · rw [self]
    exact List.cons_ne_nil _ _
  · exact show 1 < 2 ^ 30 by decide
  · exact (object (k := 424) (n := 8) (by decide) rfl).1
  · change Away (b + 424#64, 8) [(b + 352#64, 16), (b + 368#64, 48), (b + 416#64, 8)]
    region
  · change ∀ r ∈ [(b + 352#64, 16), (b + 368#64, 48)], Away r [(b + 416#64, 8)]
    refine List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩
  · change ∀ r ∈ [(b + 424#64, 8), (b + 352#64, 16), (b + 368#64, 48), (b + 416#64, 8)],
      Off simple r
    refine List.forall_mem_cons.mpr ⟨(object (k := 424) (by decide) rfl).2,
      List.forall_mem_cons.mpr ⟨(object (k := 352) (by decide) rfl).2,
      List.forall_mem_cons.mpr ⟨(object (k := 368) (by decide) rfl).2,
      List.forall_mem_singleton.mpr (object (k := 416) (by decide) rfl).2⟩⟩⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
