import BtcLean.Impl.ISA.X86.Chain.BtcdRootLoop
import BtcLean.Impl.ISA.X86.Chain.UniqueState

/-!
  # The id of the next transaction in btcd's checkBlockSanity on x86-64

  Checked claims:
  * `leads_uniqueId`: the loop that looks for equal ids asks the next structure
    btcutil.Tx for its id. The call keeps the map.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go (Given SetView Pointers BoxAt boxCells count_le)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : SetView} {c : SanityCall} {a fs : Word} {e N : Nat}
  {K : Finset (List (BitVec 8))} {more ms : List (Word × Nat)} {taken : Nat} {r : Nat → Word}
  {m : Memory} {f : Flags}

set_option maxRecDepth 65536 in
/-- The function gets the id of the transaction `i`. -/
theorem leads_uniqueId {post : State → Prop} (rt : Runtime G)
    (sets : SetLibrary G V) (mlib : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S) (room : SanityRoom G c)
    (items : Pointers G.base S (BoxAt G.base S) a c.txs) (at_bs : ∀ i < c.txs.length,
      c.bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (few : c.txs.length < 2 ^ 62)
    (short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31) {i : Nat} (lt : i < c.txs.length)
    (state : UniqueState G S V c a N K more ms taken (idCost G c.txs[i] + e) r m)
    (at0 : r 0 = BitVec.ofNat 64 i)
    (next : ∀ more q g heap, UniqueState G S V c a N K more ms taken e q heap →
      readLE heap (c.u 4 + 18446744073709551168#64) 8 = BitVec.ofNat 64 i →
      (q 0, 32) ∈ c.hs ++ more → Shown (reads G.p) 1 (q 0, 32) →
      Symbolic.Bytes heap (q 0) c.txs[i].txid.bytes →
      Leads G.p G.lib ⟨0x7c30e5#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c30b2#64, r, f, m, fs⟩ post := by
  obtain ⟨st, ⟨one_slot, two_slot⟩, pool, cross, map⟩ := state
  sanity_open room st
  have one : c.txs[i]? = some c.txs[i] := List.getElem?_eq_getElem lt
  obtain ⟨shown, inside, box⟩ := items.at_ lt
  have shown : Shown (reads G.p) 8 _ := shown
  have at_b := at_bs i lt
  rw [← item_shift] at shown inside box at_b
  have small := short _ (List.getElem_mem lt)
  xgo_run
  rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
  have mem : (S.data (a + BitVec.ofNat 64 i <<< 3) + 8#64, 24) ∈ boxCells c.bs :=
    List.mem_map.mpr ⟨_, List.mem_of_getElem? at_b, rfl⟩
  have far : Apart (c.u 4 + 18446744073709551040#64, 8)
      (S.data (a + BitVec.ofNat 64 i <<< 3), 64) := by
    refine box_far (now.less (w' := [(c.u 4 + 18446744073709551040#64, 8)]) (l' := []) (n' := [])
      (by region) (by region) (by region) le_rfl le_rfl) (.head _) box.own ?_ box.own'
    exact fun x hit other => boxes.pool.away _ mem (c.u 4 + 18446744073709551032#64, 584) (.head _)
      x other ((by region : Part (c.u 4 + 18446744073709551040#64, 8)
        (c.u 4 + 18446744073709551032#64, 584)) x hit)
  xgo_run
  replace map : V.holds 0xa03240#64 (storeLE 8 (storeLE 8 m (c.u 4 + 18446744073709551168#64)
      (BitVec.ofNat 64 i)) (c.u 4 + 18446744073709551032#64) 0x7c30e5#64)
      (c.u 4 + 18446744073709551560#64) (mapRanges (c.u 4) ++ ms) K taken := by
    unique_map sets pool map at [(c.u 4 + 18446744073709551168#64, 8),
      (c.u 4 + 18446744073709551032#64, 8)]
  refine (fun call => call _ _ (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
    (by xtx_fact) (by xtx_fact) (by xgo_side))
    (?_ : ∀ (v : Nat → Word) (g : Flags), v 4 = c.u 4 + 18446744073709551032#64 →
      v 5 = c.u 4 + 18446744073709551608#64 → v 14 = G.thread → v 46 = 0#64 → v 47 = 0#64 →
      v 0 = S.data (a + BitVec.ofNat 64 i <<< 3) → Forward v →
      Leads G.p G.lib ⟨btcdAMD64TxHashBase, v, g, _, fs⟩ post)
  intro v g at4 at5 at14 at46 at47 at0 clear
  have spill : v 4 + 8#64 = c.u 4 + 18446744073709551040#64 := by
    rw [at4]
    simp only [addLiterals, BitVec.add_assoc]
  refine leads_idBox (d := G.deep + 248) (cost := idCost G c.txs[i]) (h := c.txs[i].txid) now boxes
    pool cross cells at_b one (fun ready caches => ?_) (by region) (by region) (by xgo_side) below
    (by region) (by region) clear at46 at47 at4 at14 (by omega) (by region) (by region) (by omega)
    ?_
  · have := leads_txHash (G := G) (fs := fs) (f := g) (r := v) (tx := c.txs[i]) (hs := c.hs ++ more)
      rt mlib types types' merkle sizes (by rwa [at4, at0]) (by rw [spill]; region)
      (by rwa [spill, at0]) (by rwa [at0]) (by rwa [at0]) small
    simpa only [at4, at0, idCost] using this
  rw [at4]
  intro new
  xgo_next q heap ⟨boxes, pool, same, cross, mem, shown, value⟩
  rw [List.append_assoc] at mem
  rw [show idCost G c.txs[i] + e + (V.total N - taken) - idCost G c.txs[i] =
    e + (V.total N - taken) by omega] at now
  refine next _ q _ heap ⟨by xsanity_state, ⟨by xtx_fact, by xtx_fact⟩, pool, cross, ?_⟩
    (by xtx_fact) mem shown value
  refine sets.same map fun s mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · have part : Part s (c.u 4 + 18446744073709551032#64, 584) := by
      rcases List.mem_pair.mp mem with rfl | rfl <;> region
    refine same_spares same_refl spares part (.tail _ (.head _)) ?_
    rcases List.mem_pair.mp mem with rfl | rfl <;> region
  · exact same s mem

end BtcLean.Impl.ISA.X86.Chain
