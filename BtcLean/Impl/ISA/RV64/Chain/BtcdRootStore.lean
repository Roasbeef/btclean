import BtcLean.Impl.ISA.RV64.Chain.BtcdRootDone
import BtcLean.Impl.ISA.RV64.Chain.BtcdRootFold
import BtcLean.Impl.ISA.RV64.Chain.BtcdRootLast

/-!
  # The merkle root of all transactions in btcd on RV64

  The method calcMerkleRoot of the rolling merkle store gets an empty store and the
  transactions of a block. It computes the merkle root of their ids or of their ids
  with witnesses.

  Checked claims:
  * `leads_storeRoot`: the result is the merkle root of the consensus rules. The
    method fills the caches of the transactions with the right values.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

/-- The cost of the merkle root. The array of the roots has room for `cap` roots. -/
def storeCost (G : Program) (cap : Nat) (txs : List Tx) : Nat :=
  moveRoom G cap + (2 * idsCost G txs + 124 * G.fee)

set_option maxRecDepth 65536 in
/-- The method calcMerkleRoot returns the merkle root. -/
theorem leads_storeRoot {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {d : Word}
    {cap : Nat} {witness : Bool} {bs : List Word} {txs : List Tx} {hs : List (Word × Nat)}
    (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S) (types' : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (sizes : Linked G.p BtcdSizesRV64.image m)
    (ready : Ready G S r m ([(r 10, 32), (d, 32 * cap), (r 2 + 8#64, 72)] ++ boxCells bs) hs
      (G.deep + 352) (storeCost G cap txs))
    (store : Owned G.p.readable G.p.writable 8 (r 10, 32))
    (array : Owned G.p.readable G.p.writable 8 (d, 32 * cap))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 72))
    (at_ : StoreAt m (r 10) d cap 0 []) (small : cap ≤ 1000)
    (items : Pointers G S (BoxAt G S) (r 11) txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (r 11 + BitVec.ofNat 64 (8 * i))))
    (len : r 12 = BitVec.ofNat 64 txs.length) (flag : r 14 = if witness then 1#64 else 0#64)
    (pos : 0 < txs.length) (few : txs.length < 2 ^ 62)
    (short : ∀ tx ∈ txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32)
    (caches : List.Forall₂ (Caches G m hs) bs txs) :
    Leads G.p G.lib ⟨btcdRV64MerkleStoreBase, r, m⟩ (Returned G ⟨btcdRV64MerkleStoreBase, r, m⟩
      ([(r 10, 32), (d, 32 * cap), (r 2 + 8#64, 72)] ++ boxCells bs) (storeCost G cap txs)
      fun _ heap => ∃ new, NewCaches G m hs bs txs new heap ∧
        Symbolic.Bytes heap (r 2 + 8#64) (Merkle.root (leaves witness txs)).bytes) := by
  have entered := ready.enter_boxes (d := G.deep + 264) (n := 88) caches (by omega) (by decide) rfl
  have sa := ready.separate.1
  have da := ready.separate.2.1
  go_start 88
  simp only [subLiteral] at entered
  have fa : Away (r 2 + 18446744073709551528#64, 88) [(r 10, 32), (d, 32 * cap),
      (r 2 + 8#64, 72)] := fun s mem => away s (List.mem_append_left _
    (List.mem_append_left (boxCells bs) mem))
  replace sa : Away (r 10, 32) [(d, 32 * cap), (r 2 + 8#64, 72)] := fun s mem =>
    sa s (List.mem_append_left _ (List.mem_append_left (boxCells bs) mem))
  replace da : Away (d, 32 * cap) [(r 2 + 8#64, 72)] := fun s mem =>
    da s (List.mem_append_left _ (List.mem_append_left (boxCells bs) mem))
  clear now away
  obtain ⟨now, boxes⟩ := entered
  replace skirts := now.skirts
  obtain ⟨data, size, room, number, -⟩ := at_
  go_run 68
  go_zero heap
  clear zeros
  have changes' : Changes [(r 2 + 18446744073709551528#64, 88), (r 10, 32), (d, 32 * cap),
      (r 2 + 8#64, 72)] m heap := by region
  let c : RootCall := ⟨⟨r 2, [(r 10, 32), (d, 32 * cap), (r 2 + 8#64, 72)] ++ boxCells bs,
    storeCost G cap txs, m⟩, r 2 + 18446744073709551528#64, r 1, r 10, r 11, witness, bs, txs, hs⟩
  have args' : r 2 + 18446744073709551528#64 + 96#64 = r 2 + 8#64 := by
    simp only [addLiterals, BitVec.add_assoc]
  have fix : RootRoom G S c := by
    refine ⟨rt, msg, types, types', frame, store, ?_, ?_, ?_, items, at_bs, few, short⟩
    all_goals
      dsimp only [c]
      rw [args']
      region
  replace now := now.stores changes'
  replace boxes := boxes.stores (now.able) (by region) changes'
  have st : RootState G S c d cap 0 (forest ((leaves witness txs).take 0)) []
      (idsCost G (txs.drop 0) + (idsCost G txs + (2 * G.fee * 62 + 0))) heap := by
    rw [List.take_zero, forest, List.drop_zero]
    refine ⟨jumps, code, sizes, ?_, ?_, array, ?_, small, ⟨by tx_fact, by tx_fact, by tx_fact,
      by tx_fact, trivial⟩, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only [c]
    · rw [args']
      exact now.less (by region) (by region) (by region) le_rfl (by
        rw [storeCost, List.length_nil]
        omega)
    · rw [args']
      exact boxes.less (by region)
    · rw [args']
      region
    all_goals simp only [readMemory, addLiterals, BitVec.add_assoc]
    cases witness <;> rfl
  go_run 128
  have base : c.sp + 88#64 = r 2 := by
    dsimp only [c]
    rw [BitVec.add_assoc, show 18446744073709551528#64 + 88#64 = 0#64 from rfl, BitVec.add_zero]
  refine leads_rootLoop fix 0 (Nat.zero_le _) st ⟨by simp only [↓readPut, c],
    by simp only [↓readPut], by simp only [↓readPut, c], by simp only [↓readPut, c],
    by simp only [↓readPut, c], by simp only [↓readPut, c]⟩ (by simp only [↓readPut]) ?_
  intro d' cap' more q heap regs st
  have level : Level txs.length (forest (leaves witness txs)) (Merkle.root (leaves witness txs)) :=
    leaves_length (witness := witness) (txs := txs) ▸ Level.start fun none => by
      have := congrArg List.length none
      rw [leaves_length, List.length_nil] at this
      omega
  refine leads_rootLast fix pos level st regs (fun q st top thread' store => ?_)
    fun d' cap' n roots more' q heap even le level st top thread' store => ?_
  · exact leads_rootDone1 fix st top thread' store rfl base rfl link thread
  · refine leads_rootFold fix 62 (by decide) le even level st top thread' store ?_
    intro d' cap' n e' q heap st top thread' store
    exact leads_rootDone2 fix st top thread' store rfl base rfl link thread

end BtcLean.Impl.ISA.RV64.Chain
