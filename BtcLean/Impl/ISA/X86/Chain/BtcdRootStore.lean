import BtcLean.Impl.ISA.X86.Chain.BtcdRootDone
import BtcLean.Impl.ISA.X86.Chain.BtcdRootFold
import BtcLean.Impl.ISA.X86.Chain.BtcdRootLast

/-!
  # The merkle root of all transactions in btcd on x86-64

  The method calcMerkleRoot of the rolling merkle store gets an empty store and the
  transactions of a block. It computes the merkle root of their ids or of their ids
  with witnesses.

  Checked claims:
  * `leads_storeRoot`: the result is the merkle root of the consensus rules. The
    method fills the caches of the transactions with the right values.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Boxes Caches NewCaches Pointers BoxAt boxCells)
open BtcLean.Impl.ISA.RV64.Chain (StoreAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

/-- The cost of the merkle root. The array of the roots has room for `cap` roots. -/
def storeCost (G : Program) (cap : Nat) (txs : List Tx) : Nat :=
  moveRoom G cap + (2 * idsCost G txs + 124 * G.fee)

set_option maxRecDepth 65536 in
/-- The method calcMerkleRoot returns the merkle root. -/
theorem leads_storeRoot {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {d fs : Word}
    {cap : Nat} {witness : Bool} {bs : List Word} {txs : List Tx} {hs : List (Word × Nat)}
    {f : Flags}
    (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S) (types' : MerkleTypes S)
    (code : Linked G.p BtcdMerkleAMD64.image m) (sizes : Linked G.p BtcdSizesAMD64.image m)
    (ready : Ready G S r m ([(r 0, 32), (d, 32 * cap), (r 4 + 8#64, 72)] ++ boxCells bs) hs
      (G.deep + 360) (storeCost G cap txs))
    (store : Owned (reads G.p) (writes G.p) 8 (r 0, 32))
    (array : Owned (reads G.p) (writes G.p) 8 (d, 32 * cap))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 72))
    (at_ : StoreAt m (r 0) d cap 0 []) (small : cap ≤ 1000)
    (items : Pointers G.base S (BoxAt G.base S) (r 3) txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (r 3 + BitVec.ofNat 64 (8 * i))))
    (len : r 1 = BitVec.ofNat 64 txs.length)
    (flag : (r 6).setWidth 8 = if witness then 1#8 else 0#8)
    (pos : 0 < txs.length) (few : txs.length < 2 ^ 62)
    (short : ∀ tx ∈ txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32)
    (caches : List.Forall₂ (Caches G.base m hs) bs txs) :
    Leads G.p G.lib ⟨btcdAMD64MerkleStoreBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64MerkleStoreBase, r, f, m, fs⟩
        ([(r 0, 32), (d, 32 * cap), (r 4 + 8#64, 72)] ++ boxCells bs) (storeCost G cap txs)
        fun _ heap => ∃ new, NewCaches G.base m hs bs txs new heap ∧
          Symbolic.Bytes heap (r 4 + 8#64) (Merkle.root (leaves witness txs)).bytes) := by
  have entered := ready.enter_boxes (d := G.deep + 264) (n := 96) caches (by omega) (by decide) rfl
  have sa := ready.separate.1
  have da := ready.separate.2.1
  xgo_start 88
  simp only [subLiteral] at entered
  have fa : Away (r 4 + 18446744073709551520#64, 96) [(r 0, 32), (d, 32 * cap),
      (r 4 + 8#64, 72), (r 4, 8)] :=
    away_cons (away _ (.head _)) (away_cons (away _ (.tail _ (.head _)))
      (away_cons (away _ (.tail _ (.tail _ (.head _)))) (away_cons
        (away _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.head _)))))) away_nil)))
  replace sa : Away (r 0, 32) [(d, 32 * cap), (r 4 + 8#64, 72), (r 4, 8)] :=
    away_cons (sa _ (.head _)) (away_cons (sa _ (.tail _ (.head _)))
      (away_cons (clear _ (.head _)).symm away_nil))
  replace da : Away (d, 32 * cap) [(r 4 + 8#64, 72), (r 4, 8)] :=
    away_cons (da _ (.head _)) (away_cons (clear _ (.tail _ (.head _))).symm away_nil)
  have cells : Away (r 4, 8) (boxCells bs) := fun s mem => clear s (List.mem_append_right _ mem)
  clear now away clear
  obtain ⟨now, boxes⟩ := entered
  replace skirts := now.skirts
  obtain ⟨data, size, room, number, -⟩ := at_
  xgo_run 113
  let c : RootCall := ⟨r, m, [(r 0, 32), (d, 32 * cap), (r 4 + 8#64, 72)] ++ boxCells bs,
    storeCost G cap txs, r 0, r 3, witness, bs, txs, hs⟩
  have fix : RootRoom G S c := ⟨rt, msg, types, types', frame, below, top, link, thread,
    ⟨low_zero, high_zero⟩, store, args, by region, by region, cells, items, at_bs, few, short⟩
  refine leads_have (fun heap => RootState G S c d cap 0 (forest ((leaves witness txs).take 0)) []
      (idsCost G (txs.drop 0) + (idsCost G txs + (2 * G.fee * 62 + 0))) heap) ?_ fun st => ?_
  · rw [List.take_zero, forest, List.drop_zero]
    refine ⟨code, sizes, ?_, ?_, array, by region, small, ⟨by xtx_fact, by xtx_fact, by xtx_fact,
      by xtx_fact, trivial⟩, Nat.zero_le _, ?_, ?_, ?_, ?_⟩
    · refine (now.stores (by region)).less (by region) (by region) (by region) le_rfl ?_
      rw [storeCost, List.length_nil]
      omega
    · exact boxes.stores now.able (by region) (by region)
    all_goals dsimp only [c]
    iterate 3
      · xtx_fact
    · simp only [readMemory, flag]
      cases witness <;> rfl
  refine leads_rootLoop fix 0 (Nat.zero_le _) st (by xgo_midway) ⟨by simp only [↓readPut, c],
    by simp only [↓readPut, c], by simp only [↓readPut, c], by simp only [↓readPut, len, c],
    by simpa only [↓readPut] using flag⟩ (by xtx_fact) ?_
  intro d' cap' more q g heap mid regs st
  have level : Level txs.length (forest (leaves witness txs)) (Merkle.root (leaves witness txs)) :=
    leaves_length (witness := witness) (txs := txs) ▸ Level.start fun none => by
      have := congrArg List.length none
      rw [leaves_length, List.length_nil] at this
      omega
  refine leads_rootLast fix pos level st mid regs (fun q g st mid store result => ?_)
    fun d' cap' n roots more' q g heap even le level st mid store result => ?_
  · exact leads_rootDone1 fix st mid store result
  · refine leads_rootFold fix 62 (by decide) le even level st mid store result ?_
    intro d' cap' n e' q g heap st mid store result
    exact leads_rootDone2 fix st mid store result

end BtcLean.Impl.ISA.X86.Chain
