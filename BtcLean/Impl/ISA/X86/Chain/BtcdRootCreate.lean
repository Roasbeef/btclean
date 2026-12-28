import BtcLean.Impl.ISA.X86.Chain.BtcdRootReturn

/-!
  # The merkle store of CalcMerkleRoot in btcd on x86-64

  The function CalcMerkleRoot allocates the array of the roots, fills the structure of
  the store in its frame and calls the method calcMerkleRoot.

  Checked claims:
  * `leads_rootCreate`: from the allocation on, the function returns the merkle root.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Boxes Caches NewCaches Pointers BoxAt boxCells Fresh)
open BtcLean.Impl.ISA.RV64.Chain (StoreAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {bs : List Word}
  {txs : List Tx} {hs writes_ : List (Word × Nat)} {cost k cap : Nat} {entry a fs : Word}
  {witness : Bool} {f g : Flags}

set_option maxRecDepth 65536 in
/-- The call of the method calcMerkleRoot and the return. The store is empty. -/
theorem leads_rootMethod {d : Word} (rt : Runtime G) (msg : MessageLibrary G)
    (types : BtcdTypes S) (types' : MerkleTypes S)
    (code : Linked G.p BtcdMerkleAMD64.image m) (sizes : Linked G.p BtcdSizesAMD64.image m)
    (now : Now G.base S ⟨u 4, writes_, cost, start⟩ (u 4 + 18446744073709551456#64) (G.deep + 360)
      ((d, 32 * cap) :: calcRanges (u 4)) ((u 4, 8) :: (d, 32 * cap) :: calcRanges (u 4)) [] k m)
    (boxes : Boxes G.base S ⟨u 4, writes_, cost, start⟩ (u 4 + 18446744073709551456#64)
      ((d, 32 * cap) :: calcRanges (u 4)) bs txs hs [] m)
    (frame : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551456#64, 160))
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 64))
    (array : Owned (reads G.p) (writes G.p) 8 (d, 32 * cap))
    (far : Away (d, 32 * cap)
      [(u 4, 8), (u 4 + 18446744073709551456#64, 160), (u 4 + 8#64, 64)])
    (below : (u 4 + 18446744073709551456#64).toNat + 8 ≤ G.top)
    (top : Shown (reads G.p) 8 (u 4, 8)) (link : Canonical (readLE start (u 4) 8))
    (thread : u 14 = G.thread) (zero : u 46 = 0#64 ∧ u 47 = 0#64)
    (cells : Away (u 4, 8) (boxCells bs)) (mid : Midway G 160 u start r m)
    (ret : readLE m (u 4 + 18446744073709551456#64) 8 = 0x7b9c56#64)
    (at_ : StoreAt m (u 4 + 18446744073709551576#64) d cap 0 [])
    (self : r 0 = u 4 + 18446744073709551576#64) (list : r 3 = a)
    (len : r 1 = BitVec.ofNat 64 txs.length)
    (flag : (r 6).setWidth 8 = if witness then 1#8 else 0#8)
    (small : cap ≤ 64) (enough : storeCost G cap txs ≤ k)
    (items : Pointers G.base S (BoxAt G.base S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (pos : 0 < txs.length) (few : txs.length < 2 ^ 62)
    (short : ∀ tx ∈ txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32) :
    Leads G.p G.lib ⟨btcdAMD64MerkleStoreBase, r, f, m, fs⟩
      (Returned G ⟨entry, u, g, start, fs⟩ writes_ cost fun _ heap =>
        ∃ new, NewCaches G.base start hs bs txs new heap ∧
          Symbolic.Bytes heap (u 4 + 8#64) (Merkle.root (leaves witness txs)).bytes) := by
  subst list
  obtain ⟨top_now, base_now, thread_now, low_now, high_now, forward_now, back, saved⟩ := mid
  simp only [subLiteral] at top_now base_now saved
  have arg : r 4 + 8#64 = u 4 + 18446744073709551464#64 := by
    rw [top_now]
    simp only [addLiterals, BitVec.add_assoc]
  have still := now.world.still
  have skirts := now.skirts
  have caches : List.Forall₂ (Caches G.base m (hs ++ [])) bs txs := boxes.caches
  refine leads_boxCall (ws := [(r 0, 32), (d, 32 * cap), (r 4 + 8#64, 72)]) (d := G.deep + 360)
    (cost := storeCost G cap txs) (out := fun _ _ heap => Symbolic.Bytes heap (r 4 + 8#64)
      (Merkle.root (leaves witness txs)).bytes) now boxes cells (fun ready => ?_) .refl (by region)
    (by rw [ret]; xgo_side) below (by region) (by rw [self, arg]; region) forward_now low_now
    high_now top_now thread_now le_rfl (by rw [self, arg]; region) (by rw [self, arg]; region)
    (by rw [self, arg]; region) enough ?_
  · exact leads_storeRoot rt msg types types' code sizes ready (by rw [self]; region) array
      (by rw [arg]; region) (self ▸ at_) (by omega) items at_bs len flag pos few short caches
  rw [self, arg, top_now, ret]
  intro new
  xgo_next q heap ⟨boxes, value⟩
  refine leads_rootReturn (more := [] ++ new) ⟨code, sizes, now.less (by region) (by region)
    (by region) le_rfl le_rfl, boxes.less (by region), frame, args, below, top, link, thread, zero,
    cells, by xgo_midway⟩ value

set_option maxRecDepth 65536 in
/-- The function CalcMerkleRoot from the allocation on. -/
theorem leads_rootCreate (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S) (st : CalcFrame G S u start writes_ cost bs txs hs [] k r m)
    (size : r 1 = BitVec.ofNat 64 cap)
    (small : cap ≤ 64) (enough : G.fee + 2 * (32 * cap) + storeCost G cap txs ≤ k)
    (list : readLE m (u 4 + 40#64) 8 = a)
    (len : readLE m (u 4 + 48#64) 8 = BitVec.ofNat 64 txs.length)
    (flag : readLE m (u 4 + 64#64) 1 = if witness then 1#64 else 0#64)
    (items : Pointers G.base S (BoxAt G.base S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (pos : 0 < txs.length) (few : txs.length < 2 ^ 62)
    (short : ∀ tx ∈ txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32) :
    Leads G.p G.lib ⟨0x7b9bf0#64, r, f, m, fs⟩
      (Returned G ⟨entry, u, g, start, fs⟩ writes_ cost fun _ heap =>
        ∃ new, NewCaches G.base start hs bs txs new heap ∧
          Symbolic.Bytes heap (u 4 + 8#64) (Merkle.root (leaves witness txs)).bytes) := by
  calc_open st
  have own : Within S.I (0xa17480#64, 48) := types.hash.own
  have width : readLE S.start 0xa17480#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  xgo_run
  refine leads_have (fun heap => Boxes G.base S ⟨u 4, writes_, cost, start⟩
    (u 4 + 18446744073709551456#64) (calcRanges (u 4)) bs txs hs [] heap)
    (boxes.stores now.able (by region) (by region)) fun boxes' => ?_
  refine leads_boxes (rs := [(u 4 + 18446744073709551456#64 + 8#64, 24)])
    (cost := G.fee + 2 * (32 * cap))
    (out := fun q heap => Fresh G.base (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m
      (u 4 + 18446744073709551568#64) (BitVec.ofNat 64 cap)) (u 4 + 18446744073709551456#64)
        0x7b9c05#64) heap [] (q 0, 32 * cap) ∧ Owned (reads G.p) (writes G.p) 8 (q 0, 32 * cap))
    now boxes ?_ (by region) (by region) (by xtx_fact) (by region) (by region) (by omega) ?_
  · refine (rt.makeSlice S _ _ _ _ 32 0 cap 8 ?_ (by simpa only [↓readPut] using own)
      (by simpa only [↓readPut] using width) (by xtx_fact) (by xtx_fact) (by decide)
      (Nat.zero_le _) (by omega) (by omega) (by decide) (by decide)).mono fun t back => { back with
        out := ⟨back.out.1, back.out.2.1⟩ }
    refine leads_ready now ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> xgo_side
  xgo_next v heap ⟨boxes, fresh, array⟩
  replace boxes := boxes'.grow boxes fresh
  clear boxes'
  rename_i clear
  generalize at_d : v 0 = d at *
  xgo_run
  refine leads_rootMethod rt msg types types' code sizes ((now.stores (by region)).less
    (by region) (by region) (fun _ mem => nomatch mem) le_rfl le_rfl) (boxes.stores now.able
    (by region) (by region)) frame args array clear below top link thread ⟨low_zero, high_zero⟩
    cells (by xgo_midway) (by xtx_fact) ⟨?_, ?_, ?_, ?_, trivial⟩ (by xtx_fact) (by xtx_fact)
    (by xtx_fact) ?_ small (by omega) items at_bs pos few short
  iterate 4
    · simp only [readMemory, addLiterals, BitVec.add_assoc, List.length_nil]
  simp only [↓readPut]
  cases witness <;> rfl

end BtcLean.Impl.ISA.X86.Chain
