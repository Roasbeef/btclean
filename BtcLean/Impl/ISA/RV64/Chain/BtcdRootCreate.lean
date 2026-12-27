import BtcLean.Impl.ISA.RV64.Chain.BtcdRootReturn

/-!
  # The merkle store of CalcMerkleRoot in btcd on RV64

  The function CalcMerkleRoot allocates the array of the roots, fills the structure of
  the store in its frame and calls the method calcMerkleRoot.

  Checked claims:
  * `leads_rootCreate`: from the allocation on, the function returns the merkle root.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {bs : List Word}
  {txs : List Tx} {hs writes : List (Word × Nat)} {cost k cap : Nat} {entry a : Word}
  {witness : Bool}

set_option maxRecDepth 65536 in
/-- The call of the method calcMerkleRoot and the return. The store is empty. -/
theorem leads_rootMethod {d : Word} (rt : Runtime G) (msg : MessageLibrary G)
    (types : BtcdTypes S) (types' : MerkleTypes S) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdMerkleRV64.image m) (sizes : Linked G.p BtcdSizesRV64.image m)
    (now : Now G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551464#64) (G.deep + 352)
      [(d, 32 * cap), (u 2 + 18446744073709551464#64, 152), (u 2 + 8#64, 64)]
      [(d, 32 * cap), (u 2 + 18446744073709551464#64, 152), (u 2 + 8#64, 64)] [] k m)
    (boxes : Boxes G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551464#64)
      [(d, 32 * cap), (u 2 + 18446744073709551464#64, 152), (u 2 + 8#64, 64)] bs txs hs [] m)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551464#64, 152))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 64))
    (array : Owned G.p.readable G.p.writable 8 (d, 32 * cap))
    (fa : Away (u 2 + 18446744073709551464#64, 152) [(u 2 + 8#64, 64)])
    (clear : Away (d, 32 * cap) [(u 2 + 18446744073709551464#64, 152), (u 2 + 8#64, 64)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (back : readLE m (u 2 + 18446744073709551464#64) 8 = u 1)
    (at_ : StoreAt m (u 2 + 18446744073709551584#64) d cap 0 [])
    (ret : r 1 = 0x2e93f0#64) (top : r 2 = u 2 + 18446744073709551464#64)
    (thread : r 27 = G.thread) (self : r 10 = u 2 + 18446744073709551584#64) (list : r 11 = a)
    (len : r 12 = BitVec.ofNat 64 txs.length) (flag : r 14 = if witness then 1#64 else 0#64)
    (small : cap ≤ 311) (enough : rootCost G cap txs ≤ k)
    (items : Pointers G S (BoxAt G S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (pos : 0 < txs.length) (few : txs.length < 2 ^ 62)
    (short : ∀ tx ∈ txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32) :
    Leads G.p G.lib ⟨btcdRV64MerkleStoreBase, r, m⟩ (Returned G ⟨entry, u, start⟩ writes cost
      fun _ heap => ∃ new, NewCaches G start hs bs txs new heap ∧
        Symbolic.Bytes heap (u 2 + 8#64) (Merkle.root (leaves witness txs)).bytes) := by
  subst list
  have arg : r 2 + 8#64 = u 2 + 18446744073709551472#64 := by
    rw [top]
    simp only [addLiterals, BitVec.add_assoc]
  have caches : List.Forall₂ (Caches G m (hs ++ [])) bs txs := boxes.caches
  refine leads_boxCall (ws := [(r 10, 32), (d, 32 * cap), (r 2 + 8#64, 72)]) (d := G.deep + 352)
    (cost := rootCost G cap txs) (out := fun _ _ heap => Symbolic.Bytes heap (r 2 + 8#64)
      (Merkle.root (leaves witness txs)).bytes) now boxes (fun ready => ?_) .refl (by region)
    (by rw [ret]; decide) top thread le_rfl ?_ ?_ ?_ enough ?_
  · exact leads_storeRoot rt msg types types' jumps code sizes ready (by rw [self]; region) array
      (by rw [arg]; region) (self ▸ at_) (by omega) items at_bs len flag pos few short caches
  · rw [self, arg]
    region
  · rw [self, arg]
    region
  · rw [self, arg]
    region
  · rw [self, arg, ret]
    intro new q heap top thread was now still spares ⟨boxes, value⟩ frozen
    rv_transport frozen
    exact leads_rootReturn (more := [] ++ new) ⟨jumps, code, sizes, now.less (by region) (by region)
      (by region) le_rfl le_rfl, boxes.less (by region), frame, args, by simp only [readMemory]⟩
      link thread' top thread value

set_option maxRecDepth 65536 in
/-- The function CalcMerkleRoot from the allocation on. -/
theorem leads_rootCreate (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S) (st : CalcFrame G S u start writes cost bs txs hs [] k m)
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (fa : Away (u 2 + 18446744073709551464#64, 152) [(u 2 + 8#64, 64)])
    (top : r 2 = u 2 + 18446744073709551464#64) (thread : r 27 = G.thread)
    (type : r 10 = 0x4e33c0#64) (none : r 11 = 0#64) (size : r 12 = BitVec.ofNat 64 cap)
    (small : cap ≤ 311) (enough : G.fee + 2 * (32 * cap) + rootCost G cap txs ≤ k)
    (list : readLE m (u 2 + 40#64) 8 = a)
    (len : readLE m (u 2 + 48#64) 8 = BitVec.ofNat 64 txs.length)
    (flag : readLE m (u 2 + 64#64) 1 = if witness then 1#64 else 0#64)
    (room : readLE m (u 2 + 18446744073709551576#64) 8 = BitVec.ofNat 64 cap)
    (items : Pointers G S (BoxAt G S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (pos : 0 < txs.length) (few : txs.length < 2 ^ 62)
    (short : ∀ tx ∈ txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32) :
    Leads G.p G.lib ⟨0x2e93d2#64, r, m⟩ (Returned G ⟨entry, u, start⟩ writes cost fun _ heap =>
      ∃ new, NewCaches G start hs bs txs new heap ∧
        Symbolic.Bytes heap (u 2 + 8#64) (Merkle.root (leaves witness txs)).bytes) := by
  obtain ⟨jumps, code, sizes, now, boxes, frame, args, back⟩ := st
  have still := now.world.still
  have skirts := now.skirts
  have own : Within S.I (0x4e33c0#64, 48) := types.hash.own
  have width : readLE S.start 0x4e33c0#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  go_run
  have arg : r 2 + 8#64 = u 2 + 18446744073709551472#64 := by
    rw [top]
    simp only [addLiterals, BitVec.add_assoc]
  refine leads_boxes (rs := [(r 2 + 8#64, 24)]) (cost := G.fee + 2 * (32 * cap))
    (out := fun q heap => Fresh G m heap [] (q 10, 32 * cap) ∧
      Owned G.p.readable G.p.writable 8 (q 10, 32 * cap)) now boxes ?_ .refl (by region)
    (by tx_fact) (by tx_fact) (by rw [arg]; region) (by rw [arg]; region) (by omega) ?_
  · refine Leads.mono (rt.makeSlice S _ _ 32 0 cap 8 ?_ (by simpa only [↓readPut] using own)
      (by simpa only [↓readPut] using width) (by tx_fact) (by tx_fact)
      (by decide) (Nat.zero_le _) (by omega) (by omega) (by decide) (by decide)) fun t back => ?_
    · refine now.ready .refl (by simp only [↓readPut]; decide) (by tx_fact) (by tx_fact) ?_ ?_ ?_
        (by omega) (by omega) ?_
      · simp only [↓readPut]
        region
      · simp only [↓readPut]
        region
      · exact fun _ mem => nomatch mem
      · exact ⟨(fun _ mem => nomatch mem), trivial⟩
    · simp only [↓readPut] at back
      rw [← top] at back
      exact { back with out := ⟨back.out.1, back.out.2.1⟩ }
  rw [arg]
  go_next v heap ⟨boxes', fresh, array⟩
  replace boxes := boxes.grow boxes' fresh
  clear boxes'
  rename_i clear
  generalize at_d : v 10 = d at *
  go_run
  refine leads_rootMethod rt msg types types' jumps code sizes ?_ (boxes.stores now.able
    (by region) (by region)) frame args array fa clear link thread' (by simp only [readMemory])
    ?_ (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
    small le_rfl items at_bs pos few short
  · go_state
  · refine ⟨?_, ?_, ?_, ?_, trivial⟩
    all_goals simp only [readMemory, addLiterals, BitVec.add_assoc, List.length_nil]

end BtcLean.Impl.ISA.RV64.Chain
