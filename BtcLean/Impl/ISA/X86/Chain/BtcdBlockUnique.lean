import BtcLean.Impl.ISA.X86.Chain.BtcdUniqueFind
import BtcLean.Impl.ISA.X86.Chain.BtcdUniqueId
import BtcLean.Impl.ISA.X86.Chain.BtcdUniqueInsert

/-!
  # Equal transactions in btcd's checkBlockSanity on x86-64

  Checked claims:
  * `leads_sanityUnique`: the function puts the ids of all transactions into a map.
    It rejects a block with two equal ids.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Given SetView Pointers BoxAt Held hashKey mem_hashKeys hashKeys_concat)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : SetView} {c : SanityCall} {a fs : Word} {e N : Nat}

/-- This pays for the ids of these transactions. -/
def hashCost (G : Program) (txs : List Tx) : Nat := (txs.map (idCost G)).sum

set_option maxRecDepth 65536 in
/-- The map has the ids of the first `i` transactions. The function goes on at
`0x7c310e` if two ids are equal and otherwise at `0x7c3191`. -/
theorem leads_sanityUnique {post : State → Prop} (rt : Runtime G)
    (sets : SetLibrary G V) (mlib : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S) (room : SanityRoom G c)
    (items : Pointers G.base S (BoxAt G.base S) a c.txs) (at_bs : ∀ i < c.txs.length,
      c.bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (few : c.txs.length < 2 ^ 62) (many : c.txs.length ≤ N)
    (short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31) {i : Nat} (le : i ≤ c.txs.length)
    {more ms : List (Word × Nat)} {taken : Nat} {r : Nat → Word} {m : Memory} {f : Flags}
    (state : UniqueState G S V c a N (((c.txs.take i).map Tx.txid).map hashKey).toFinset more ms
      taken (hashCost G (c.txs.drop i) + e) r m) (at0 : r 0 = BitVec.ofNat 64 i)
    (unique : ((c.txs.take i).map Tx.txid).Nodup)
    (bad : ¬(c.txs.map Tx.txid).Nodup → ∀ more h q g heap, SanityState G S c more e q heap →
      Held G.base (c.u 4 + 18446744073709551032#64) heap (h, 32) → Shown (reads G.p) 1 (h, 32) →
      Away (h, 32) (sanityRanges (c.u 4)) →
      readLE heap (c.u 4 + 18446744073709551472#64) 8 = h →
      Leads G.p G.lib ⟨0x7c310e#64, q, g, heap, fs⟩ post)
    (good : (c.txs.map Tx.txid).Nodup → ∀ more q g heap, SanityState G S c more e q heap →
      SanitySlots c a heap → q 1 = BitVec.ofNat 64 c.txs.length →
      Leads G.p G.lib ⟨0x7c3191#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c30b2#64, r, f, m, fs⟩ post := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · have st : SanityState G S c more e r m := state.st.less (by omega)
    have slots_ := state.slots
    rw [List.take_length] at unique
    clear state bad
    sanity_open room st
    obtain ⟨one_slot, two_slot⟩ := slots_
    xgo_run
    rw [ite_eq_left le_rfl]
    exact good unique more _ _ m (by xsanity_state) ⟨by xtx_fact, by xtx_fact⟩ (by xtx_fact)
  have paid : hashCost G (c.txs.drop i) = idCost G c.txs[i] + hashCost G (c.txs.drop (i + 1)) := by
    rw [List.drop_eq_getElem_cons lt, hashCost, List.map_cons, List.sum_cons, ← hashCost]
  rw [paid, Nat.add_assoc] at state
  refine leads_uniqueId rt sets mlib types types' room items at_bs few short lt state at0
    fun more q g heap state index mem shown value => ?_
  refine leads_uniqueFind sets room state index mem shown value rfl
    fun q g heap state index slot value => ?_
  by_cases dup : c.txs[i].txid ∈ (c.txs.take i).map Tx.txid
  · rw [ite_eq_left (mem_hashKeys.mpr dup)]
    refine bad (fun all => ?_) _ _ _ _ _ (state.st.less (by omega)) (state.st.boxes.held _ mem)
      shown (state.st.boxes.away _ mem) slot
    rw [← List.take_append_drop i c.txs, List.map_append, List.nodup_append] at all
    refine all.2.2 _ dup _ (List.mem_map_of_mem ?_) rfl
    rw [List.drop_eq_getElem_cons lt]
    exact List.mem_cons_self
  rw [ite_eq_right (mem_hashKeys.not.mpr dup)]
  refine leads_uniqueInsert sets room ?_ state index slot mem shown value
    fun ms taken q g heap state at0 => ?_
  · refine (List.toFinset_card_le _).trans_lt ?_
    rw [List.length_map, List.length_map, List.length_take]
    omega
  have done : (c.txs.take (i + 1)).map Tx.txid =
      (c.txs.take i).map Tx.txid ++ [c.txs[i].txid] := by
    rw [List.take_succ_eq_append_getElem lt, List.map_append]
    rfl
  rw [← hashKeys_concat, ← done] at state
  refine leads_sanityUnique rt sets mlib types types' room items at_bs few many short
    (i := i + 1) lt state (by rw [at0, BitVec.ofNat_add]) ?_ bad good
  rw [done]
  refine List.nodup_append.mpr ⟨unique, List.nodup_singleton _, ?_⟩
  rintro x one y two rfl
  exact dup (List.mem_singleton.mp two ▸ one)
termination_by c.txs.length - i

end BtcLean.Impl.ISA.X86.Chain
