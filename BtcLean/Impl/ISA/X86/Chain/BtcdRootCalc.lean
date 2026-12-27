import BtcLean.Impl.ISA.X86.Chain.BtcdRootCreate
import BtcLean.Impl.ISA.X86.Chain.BtcdRootSize

/-!
  # The function CalcMerkleRoot of btcd on x86-64

  The function creates an empty merkle store and passes it with the transactions to
  the method calcMerkleRoot.

  Checked claims:
  * `leads_calcMerkleRoot`: the result is the merkle root of the consensus rules. The
    function fills the caches of the transactions with the right values.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Boxes Caches NewCaches Pointers BoxAt boxCells)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

/-- The cost of the function CalcMerkleRoot. -/
def calcCost (G : Program) (txs : List Tx) : Nat := G.fee + 2 * (32 * 64) + storeCost G 0 txs

set_option maxRecDepth 65536 in
/-- The function CalcMerkleRoot returns the merkle root. -/
theorem leads_calcMerkleRoot {G : Program} {S : Given} {r : Nat → Word} {m : Memory}
    {witness : Bool} {bs : List Word} {txs : List Tx} {hs : List (Word × Nat)} {f : Flags}
    {fs : Word}
    (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S) (types' : MerkleTypes S)
    (code : Linked G.p BtcdMerkleAMD64.image m) (sizes : Linked G.p BtcdSizesAMD64.image m)
    (ready : Ready G S r m ([(r 4 + 8#64, 64)] ++ boxCells bs) hs (G.deep + 520) (calcCost G txs))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 64))
    (items : Pointers G.base S (BoxAt G.base S) (r 0) txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (r 0 + BitVec.ofNat 64 (8 * i))))
    (len : r 3 = BitVec.ofNat 64 txs.length)
    (flag : (r 7).setWidth 8 = if witness then 1#8 else 0#8)
    (pos : 0 < txs.length) (few : txs.length < 2 ^ 62)
    (short : ∀ tx ∈ txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32)
    (caches : List.Forall₂ (Caches G.base m hs) bs txs) :
    Leads G.p G.lib ⟨btcdAMD64MerkleRootBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64MerkleRootBase, r, f, m, fs⟩ ([(r 4 + 8#64, 64)] ++ boxCells bs)
        (calcCost G txs) fun _ heap => ∃ new, NewCaches G.base m hs bs txs new heap ∧
          Symbolic.Bytes heap (r 4 + 8#64) (Merkle.root (leaves witness txs)).bytes) := by
  have entered := ready.enter_boxes (d := G.deep + 360) (n := 160) caches (by omega) (by decide) rfl
  xgo_start 152
  simp only [subLiteral] at entered
  have fa : Away (r 4 + 18446744073709551456#64, 160) [(r 4 + 8#64, 64), (r 4, 8)] :=
    away_cons (away _ (.head _)) (away_cons
      (away _ (.tail _ (List.mem_append_right _ (.head _)))) away_nil)
  have cells : Away (r 4, 8) (boxCells bs) := fun s mem => clear s (.tail _ mem)
  clear now away clear
  obtain ⟨now, boxes⟩ := entered
  replace skirts := now.skirts
  xgo_run 75
  refine leads_rootSize code (start := m) (u := r) (by xgo_midway) fun q g cap mid size small => ?_
  have cheaper : storeCost G cap txs ≤ storeCost G 0 txs :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  refine leads_rootCreate rt msg types types' ⟨code, sizes, now.stores (by region),
    boxes.stores now.able (by region) (by region), frame, args, below, top, link, thread,
    ⟨low_zero, high_zero⟩, cells, mid⟩ size small (by rw [calcCost]; omega) (by xtx_fact)
    (by xtx_fact) ?_ items at_bs pos few short
  simp only [readMemory, flag]
  cases witness <;> rfl

end BtcLean.Impl.ISA.X86.Chain
