import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockFirst
import BtcLean.Impl.ISA.RV64.Chain.BtcdRootStep
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxPool
import BtcLean.Impl.ISA.RV64.Chain.Go.HashKey

/-!
  # The search for equal ids in btcd's checkBlockSanity on RV64

  Checked claims:
  * `leads_sanityUnique`: the function rejects a block with two equal transaction
    ids, and otherwise goes on at the signature operations.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : SetView} {c : SanityCall} {a : Word} {e N : Nat}

/-- This pays for the ids of these transactions. -/
def hashCost (G : Program) (txs : List Tx) : Nat := (txs.map (idCost G)).sum

set_option maxRecDepth 65536 in
/-- The map has the ids of the first `i` transactions. The function goes on at
`0x2fa850` if two ids are equal and otherwise at `0x304a48`. -/
theorem leads_sanityUnique {post : Btcd.RiscV.State → Prop} (rt : Runtime G)
    (sets : SetLibrary G V) (msg_ : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S) (room : SanityRoom G c)
    (items : Pointers G S (BoxAt G S) a c.txs) (at_bs : ∀ i < c.txs.length,
      c.bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (few : c.txs.length < 2 ^ 62) (many : c.txs.length ≤ N)
    (short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31) {i : Nat} (le : i ≤ c.txs.length)
    {more ms : List (Word × Nat)} {taken : Nat} {r : Nat → Word} {m : Memory}
    (st : SanityState G S c more (hashCost G (c.txs.drop i) + e + (V.total N - taken)) r m)
    (slots_ : SanitySlots c a m)
    (pool : Pool G S c.A c.sp [(c.sp, 576), (c.sp + 584#64, 40)] ms m)
    (cross : ∀ s ∈ ms, Away s (boxCells c.bs ++ (c.hs ++ more)))
    (map : V.holds 0x4ec8a0#64 m (c.sp + 528#64)
      ([(c.sp + 528#64, 48), (c.sp + 144#64, 272)] ++ ms)
      (((c.txs.take i).map Tx.txid).map hashKey).toFinset taken)
    (at5 : r 5 = a + BitVec.ofNat 64 (8 * i)) (at6 : r 6 = a) (at7 : r 7 = BitVec.ofNat 64 i)
    (unique : ((c.txs.take i).map Tx.txid).Nodup)
    (bad : ¬(c.txs.map Tx.txid).Nodup → ∀ more h q heap, SanityState G S c more e q heap →
      Held G c.sp heap (h, 32) → Shown G.p.readable 1 (h, 32) →
      Away (h, 32) [(c.sp, 576), (c.sp + 584#64, 40)] → readLE heap (c.sp + 440#64) 8 = h →
      Leads G.p G.lib ⟨0x2fa850#64, q, heap⟩ post)
    (good : (c.txs.map Tx.txid).Nodup → ∀ more q heap, SanityState G S c more e q heap →
      SanitySlots c a heap → q 6 = a → q 8 = BitVec.ofNat 64 c.txs.length →
      Leads G.p G.lib ⟨0x304a48#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fa81e#64, r, m⟩ post := by
  obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread, back,
    self, msg⟩ := st
  obtain ⟨one_slot, two_slot⟩ := slots_
  have frame := room.frame
  have args := room.args
  have still := now.world.still
  have skirts := now.skirts
  go_run
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [ite_eq_left le_rfl]
    rw [List.take_length] at unique
    exact good unique more _ m (by sanity_state) ⟨by tx_fact, by tx_fact⟩ (by tx_fact)
      (by tx_fact)
  rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
  have one : c.txs[i]? = some c.txs[i] := List.getElem?_eq_getElem lt
  obtain ⟨shown, inside, box⟩ := items.at_ lt
  have at_b := at_bs i lt
  have small := short _ (List.getElem_mem lt)
  have paid : hashCost G (c.txs.drop i) = idCost G c.txs[i] + hashCost G (c.txs.drop (i + 1)) := by
    rw [List.drop_eq_getElem_cons lt, hashCost, List.map_cons, List.sum_cons, ← hashCost]
  rw [paid] at now
  generalize at_p : a + BitVec.ofNat 64 (8 * i) = p at *
  have mem : (S.data p + 8#64, 24) ∈ boxCells c.bs :=
    List.mem_map.mpr ⟨_, List.mem_of_getElem? at_b, rfl⟩
  have far : Apart (c.sp + 8#64, 8) (S.data p, 64) := by
    refine box_far (now.less (w' := [(c.sp + 8#64, 8)]) (l' := []) (n' := []) (by region)
      (by region) (by region) le_rfl le_rfl) (.head _) box.own ?_ box.own'
    exact fun x hit other => boxes.pool.away _ mem (c.sp, 576) (.head _) x other
      ((by region : Part (c.sp + 8#64, 8) (c.sp, 576)) x hit)
  go_run
  refine (fun call => call _ (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact))
    (?_ : ∀ u : Nat → Word, u 1 = 0x2fa832#64 → u 2 = c.sp → u 27 = G.thread → u 10 = S.data p →
      Leads G.p G.lib ⟨btcdRV64TxHashBase, u, _⟩ post)
  intro u ret top thread at10
  have map := pool.map sets map (w := [(c.sp + 136#64, 8), (c.sp + 520#64, 8)])
    (m' := storeLE 8 (storeLE 8 m (c.sp + 136#64) (BitVec.ofNat 64 i)) (c.sp + 520#64) p)
    (by region) (by region) (by simpa using ⟨by region, by region⟩)
  refine leads_idBox now boxes pool cross at_b one (d := G.deep + 240) (cost := idCost G c.txs[i])
    (h := c.txs[i].txid) (fun ready caches => ?_) (by region) (by region) (by rw [ret]; decide)
    top thread (by omega) (by region) (by region) (by omega) ?_
  · have := leads_txHash (r := u) (tx := c.txs[i]) (hs := c.hs ++ more) rt msg_ types types' jumps
      merkle sizes (by rwa [top, at10]) (by rw [top]; region) (by rwa [top, at10])
      (by rwa [at10]) (by rwa [at10]) small
    simpa only [top, at10, idCost] using this
  rw [ret]
  intro new q heap top thread was now still spares ⟨boxes, pool, same, cross, mem, shown, value⟩
    frozen
  rv_transport frozen
  rw [List.append_assoc] at mem
  have own_h : Held G c.sp heap (q 10, 32) := boxes.held _ mem
  have away_h : Away (q 10, 32) [(c.sp, 576), (c.sp + 584#64, 40)] := boxes.away _ mem
  rw [show idCost G c.txs[i] + hashCost G (c.txs.drop (i + 1)) + e + (V.total N - taken) -
    idCost G c.txs[i] = hashCost G (c.txs.drop (i + 1)) + e + (V.total N - taken) by omega] at now
  generalize at_h : q 10 = h at *
  have map : V.holds 0x4ec8a0#64 heap (c.sp + 528#64)
      ([(c.sp + 528#64, 48), (c.sp + 144#64, 272)] ++ ms)
      (((c.txs.take i).map Tx.txid).map hashKey).toFinset taken := by
    refine sets.same map fun s mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · have part : Part s (c.sp, 576) := by rcases List.mem_pair.mp mem with rfl | rfl <;> region
      refine same_spares same_refl spares part (.head _) ?_
      rcases List.mem_pair.mp mem with rfl | rfl <;> region
    · exact same s mem
  go_run
  refine leads_findBox sets now boxes pool cross (n := 32) (g := 272)
    (ps := [(c.sp + 528#64, 48), (c.sp + 144#64, 272)])
    (K := (((c.txs.take i).map Tx.txid).map hashKey).toFinset) (c := taken)
    (b := hashKey c.txs[i].txid)
    ?inside ?type ?map ?stores ?link ?top ?thread ?deep ?sub ?use ?own ?key ?bytes ?shown ?far ?next
  case key => simpa only [↓readPut] using own_h
  case bytes =>
    simp only [↓readPut]
    exact hashKey_at (value.same (Hash256.length_val _) (by region))
  case map =>
    simp only [↓readPut]
    exact pool.map sets map (w := [(c.sp + 440#64, 8)]) (by region) (by region)
      (List.forall_mem_singleton.mpr (by region))
  case next =>
    go_next q heap ⟨boxes, same, pool, map, found⟩
    have own_h := boxes.held _ mem
    have value := (value.same (Hash256.length_val _) (by region)).same (Hash256.length_val _)
      (same _ (List.mem_append_right _ mem))
    by_cases dup : c.txs[i].txid ∈ (c.txs.take i).map Tx.txid
    · rw [ite_eq_left (mem_hashKeys.mpr dup)] at found
      go_run 1344
      refine bad (fun all => ?_) _ h _ _ (by sanity_state) own_h shown away_h (by tx_fact)
      rw [← List.take_append_drop i c.txs, List.map_append, List.nodup_append] at all
      refine all.2.2 _ dup _ (List.mem_map_of_mem ?_) rfl
      rw [List.drop_eq_getElem_cons lt]
      exact List.mem_cons_self
    rw [ite_eq_right (mem_hashKeys.not.mpr dup)] at found
    go_run
    refine leads_insertBox sets now boxes pool cross (n := 32) (g := 272)
      (ps := [(c.sp + 528#64, 48), (c.sp + 144#64, 272)])
      (K := (((c.txs.take i).map Tx.txid).map hashKey).toFinset) (c := taken)
      (b := hashKey c.txs[i].txid)
      ?inside_ ?type_ ?map_ ?few_ ?stores_ ?link_ ?top_ ?thread_ ?deep_ ?sub_ ?use_ ?key_ ?bytes_
      ?shown_ ?far_ ?near_ ?nearer_ ?next_
    case few_ =>
      refine (List.toFinset_card_le _).trans_lt ?_
      rw [List.length_map, List.length_map, List.length_take]
      omega
    case key_ => simpa only [↓readPut] using own_h
    case bytes_ => simpa only [↓readPut] using hashKey_at value
    case nearer_ =>
      simp only [↓readPut]
      exact fun s one => (cross s one _ (List.mem_append_right _ mem)).symm
    case next_ =>
      clear found
      intro ms' taken'
      go_next q heap ⟨boxes, pool, cross, map, elem⟩
      go_run 1294
      have done : (c.txs.take (i + 1)).map Tx.txid =
          (c.txs.take i).map Tx.txid ++ [c.txs[i].txid] := by
        rw [List.take_succ_eq_append_getElem lt, List.map_append]
        rfl
      refine leads_sanityUnique rt sets msg_ types types' room items at_bs few many short
        (i := i + 1) lt (by sanity_state) ⟨by tx_fact, by tx_fact⟩ pool cross ?_ ?_ (by tx_fact)
        ?_ ?_ bad good
      · rw [done, hashKeys_concat]
        exact map
      · simp only [↓readPut, ← at_p, BitVec.add_assoc]
        congr 1
        bv_omega
      · simp only [↓readPut, BitVec.ofNat_add]
      · rw [done]
        refine List.nodup_append.mpr ⟨unique, List.nodup_singleton _, ?_⟩
        rintro x one y two rfl
        exact dup (List.mem_singleton.mp two ▸ one)
    all_goals go_side
  all_goals go_side
termination_by c.txs.length - i

end BtcLean.Impl.ISA.RV64.Chain
