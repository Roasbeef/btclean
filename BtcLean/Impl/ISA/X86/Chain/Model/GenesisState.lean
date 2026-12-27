import BtcLean.Impl.ISA.RV64.Chain.Model.GenesisState
import BtcLean.Impl.ISA.X86.Chain.Model.HeaderPage
import BtcLean.Impl.ISA.X86.Chain.Model.Library

/-!
  # The state of a header chain that only has the genesis block on x86-64

  The tree of headers and the storage are those of the
  [module for RV64](../../../RV64/Chain/Model/GenesisState.lean).

  Checked claims:
  * `page_range`: the ranges around the BlockChain are free memory.
  * `genesis_headers`: the page of `pageBytes` is the state that
    maybeAcceptBlockHeader expects.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (HeadersAt HeaderTree growTree_self)
open BtcLean.Impl.ISA.RV64.Chain.Model (Entry first_part genesisStore genesisTree
  genesisTree_cases genesisTree_length part_at valueIn)
open BtcLean.Impl.ISA.RV64.Go (ChainAt Given Off ViewIn hashKey hashKey_injective keyAt)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Go Wide

variable {P : HeaderChainParams} {S : Given} {m : Memory} {a b : Word}

/-- The program may write each range near the BlockChain, and it is not on the
stack. -/
theorem page_range {k n : Nat} (low : b.toNat + 432 ≤ 0x10000000) (even : b.toNat % 8 = 0)
    (high : 0x0f001000 ≤ b.toNat) (le : k + n ≤ 432) (step : k % 8 = 0) :
    Owned (reads simple.p) (writes simple.p) 8 (b + BitVec.ofNat 64 k, n) ∧
      Off simple.base (b + BitVec.ofNat 64 k, n) := by
  have both := RV64.Chain.Model.page_range low even high le step
  refine ⟨Low.owned (fun x hit => ?_) both.1, both.2⟩
  have hit : (x - (b + BitVec.ofNat 64 k)).toNat < n := hit
  change x.toNat < 2 ^ 47
  bv_omega

/-- The page is the state before the first header. -/
theorem genesis_headers (page : PageFields ⟨fun _ => True, m⟩ b a P.genesis.hash)
    (chain : ChainAt simple.base S a [P.genesis]) (status : Within S.I (a + 112#64, 1))
    (start : S.start = m) (own : Within S.I (b + 304#64, 8)) (tree : HeaderTree P (genesisTree P))
    (low : b.toNat + 432 ≤ 0x10000000) (even : b.toNat % 8 = 0) (high : 0x0f001000 ≤ b.toNat) :
    HeadersAt simple.base indexMaps P S m (b + 256#64) (b + 320#64) (genesisStore m b)
      (genesisTree P) P.genesis.hash := by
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
  have shown {k n : Nat} (le : k + n ≤ 432) (step : k % 8 = 0) :=
    (RV64.Chain.Model.page_range (b := b) low even high le step).1.toShown
  have near {k n : Nat} (le : k + n ≤ 432) : Low (b + BitVec.ofNat 64 k, n) := fun x hit => by
    have hit : (x - (b + BitVec.ofNat 64 k)).toNat < n := hit
    change x.toNat < 2 ^ 47
    bv_omega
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
    ⟨shown (k := 368) (by decide) rfl, ⟨_, .tail _ (.head _), first_part (by decide)⟩,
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
    refine ⟨⟨shown (k := 352) (by decide) rfl, ⟨_, .head _, fun _ => id⟩, ?_,
      [b + 368#64], ⟨first.1, ?_, entry, ?_⟩, le_rfl, rfl⟩, List.forall_mem_cons.mpr
        ⟨near (k := 352) (by decide), List.forall_mem_singleton.mpr
          (near (k := 368) (by decide))⟩⟩
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact first.2
    · exact some (k := 368) (by decide)
    · simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact last
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [show readLE m (b + 312#64) 8 = _ from set]
    exact ⟨⟨some (k := 416) (by decide), shown (k := 416) (by decide) rfl,
      ⟨_, .head _, fun _ => id⟩, [], none, rfl⟩, List.forall_mem_singleton.mpr
        (near (k := 416) (by decide))⟩
  · exact fun _ mem => absurd mem (Finset.notMem_empty _)
  · constructor
    · intro H
      change ChainAt simple.base S (valueIn m [b + 368#64] (hashKey H)) _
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
  · change ViewIn simple.base S m _ (b + 424#64)
      (valueIn m [b + 368#64] (hashKey P.genesis.hash)) 1 _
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
      Off simple.base r
    refine List.forall_mem_cons.mpr ⟨(object (k := 424) (by decide) rfl).2,
      List.forall_mem_cons.mpr ⟨(object (k := 352) (by decide) rfl).2,
      List.forall_mem_cons.mpr ⟨(object (k := 368) (by decide) rfl).2,
      List.forall_mem_singleton.mpr (object (k := 416) (by decide) rfl).2⟩⟩⟩

end BtcLean.Impl.ISA.X86.Chain.Model
