import BtcLean.Impl.ISA.RV64.Chain.BtcdRootCreate
import BtcLean.Impl.ISA.RV64.Chain.BtcdRootSize

/-!
  # The function CalcMerkleRoot of btcd on RV64

  The function creates an empty merkle store and passes it with the transactions to
  the method calcMerkleRoot.

  Checked claims:
  * `leads_calcMerkleRoot`: the result is the merkle root of the consensus rules. The
    function fills the caches of the transactions with the right values.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

/-- The cost of the function CalcMerkleRoot. -/
def calcCost (G : Program) (txs : List Tx) : Nat := G.fee + 2 * (32 * 311) + storeCost G 0 txs

set_option maxRecDepth 65536 in
/-- The function CalcMerkleRoot returns the merkle root. -/
theorem leads_calcMerkleRoot {G : Program} {S : Given} {r : Nat → Word} {m : Memory}
    {witness : Bool} {bs : List Word} {txs : List Tx} {hs : List (Word × Nat)}
    (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S) (types' : MerkleTypes S)
    (table : LenTable G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (sizes : Linked G.p BtcdSizesRV64.image m)
    (ready : Ready G S r m ([(r 2 + 8#64, 64)] ++ boxCells bs) hs (G.deep + 504) (calcCost G txs))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 64))
    (items : Pointers G S (BoxAt G S) (r 10) txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (r 10 + BitVec.ofNat 64 (8 * i))))
    (len : r 11 = BitVec.ofNat 64 txs.length) (flag : r 13 = if witness then 1#64 else 0#64)
    (pos : 0 < txs.length) (few : txs.length < 2 ^ 62)
    (short : ∀ tx ∈ txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32)
    (caches : List.Forall₂ (Caches G m hs) bs txs) :
    Leads G.p G.lib ⟨btcdRV64MerkleRootBase, r, m⟩ (Returned G ⟨btcdRV64MerkleRootBase, r, m⟩
      ([(r 2 + 8#64, 64)] ++ boxCells bs) (calcCost G txs)
      fun _ heap => ∃ new, NewCaches G m hs bs txs new heap ∧
        Symbolic.Bytes heap (r 2 + 8#64) (Merkle.root (leaves witness txs)).bytes) := by
  have entered := ready.enter_boxes (d := G.deep + 352) (n := 152) caches (by omega) (by decide) rfl
  go_start 152
  simp only [subLiteral] at entered
  have fa : Away (r 2 + 18446744073709551464#64, 152) [(r 2 + 8#64, 64)] := fun s mem =>
    away s (List.mem_append_left _ (List.mem_append_left (boxCells bs) mem))
  clear now away
  obtain ⟨now, boxes⟩ := entered
  replace skirts := now.skirts
  go_run 68
  go_zero heap
  clear zeros
  have changes' : Changes [(r 2 + 18446744073709551464#64, 152), (r 2 + 8#64, 64)] m heap := by
    region
  have saved : readLE heap (r 2 + 40#64) 8 = r 10 := by simp only [readMemory]
  have saved1 : readLE heap (r 2 + 48#64) 8 = BitVec.ofNat 64 txs.length := by
    simp only [readMemory]
  have saved3 : readLE heap (r 2 + 64#64) 1 = if witness then 1#64 else 0#64 := by
    simp only [readMemory]
    cases witness <;> rfl
  have back : readLE heap (r 2 + 18446744073709551464#64) 8 = r 1 := by simp only [readMemory]
  replace now := now.stores changes'
  replace boxes := boxes.stores now.able (by region) changes'
  clear changes changes'
  refine leads_rootSize table code ?_ ?_
  · simp only [↓readPut]
    intro zero
    have := congrArg BitVec.toNat zero
    simp only [BitVec.toNat_ofNat] at this
    omega
  intro q cap top thread digits small
  simp only [↓readPut] at top thread
  go_run 202
  have cheaper : storeCost G cap txs ≤ storeCost G 0 txs :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  exact leads_rootCreate rt msg types types' ⟨jumps, code, sizes, now.stores (by region),
    boxes.stores now.able (by region) (by region), frame, args, by simp only [readMemory]⟩ link
    ‹r 27 = G.thread› (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) small
    (by rw [calcCost]; omega) (by simp only [readMemory]) (by simp only [readMemory])
    (by simp only [readMemory]) (by simp only [readMemory]) items at_bs pos few short

end BtcLean.Impl.ISA.RV64.Chain
