import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdViewSearch

/-!
  # The questions to a view of the block chain in btcd on RV64

  Each function takes the lock of the view, looks into the array of the nodes,
  and releases the lock. The theorems are for a free lock.

  Checked claims:
  * `leads_viewTip`: Tip returns the node of the last block.
  * `leads_viewFork`: FindFork returns the last common block of the chain of a
    node and the view.
  * `leads_viewContains`: Contains says whether the view has a node.
  * `leads_viewNode`: NodeByHeight returns the node at a height.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader} {t : Word}

/-- RISC-V tests two words for equality with a subtraction. -/
theorem seqz_sub (a b : Word) : ((a - b).toNat < 1) ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h, BitVec.sub_self]; decide⟩
  bv_omega

/-- A small count is zero as a word only if it is zero. -/
theorem count_zero {n : Nat} (low : n < 2 ^ 64) : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

set_option maxRecDepth 65536 in
/-- `Tip` returns the node of the last block. -/
theorem leads_viewTip (code : Linked G.p BtcdViewRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10, 4)] [] (G.deep + 32) 0)
    (_spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (lock : Owned G.p.readable G.p.writable 4 (r 10, 4)) (free : readLE m (r 10) 4 = 0#64)
    (view : ViewAt G S (r 10) t l) :
    Leads G.p G.lib ⟨btcdRV64ViewTipBase, r, m⟩
      (Returned G ⟨btcdRV64ViewTipBase, r, m⟩ [(r 2 + 8#64, 8), (r 10, 4)] 0 fun q heap =>
        q 10 = t ∧ readLE heap (r 10) 4 = 0#64) := by
  have own := view.own
  have shown := view.shown
  have size := view.size
  go_start 32
  go_run
  obtain _ | ⟨head, rest⟩ := l
  · rw [ite_eq_left (show BitVec.ofNat 64 [].length = 0#64 from rfl)]
    go_run
    go_return
    exact ⟨view.chain.symm, by simp only [readMemory]; decide⟩
  · have low := view.chain.low
    have last := view.nodes rest.length (by simp)
    have shown' := word_shown view.words (k := rest.length) (by simp)
    have own' := view.inner.part (word_part _ (k := rest.length) (by simp))
    rw [List.length_cons] at low
    rw [ite_eq_right ((count_zero (by rw [List.length_cons]; omega)).not.mpr (by simp))]
    rw [List.length_cons] at last size ⊢
    rw [Nat.add_sub_cancel, Nat.sub_self, back] at last
    go_run 92
    rw [count_pred, count_shift, BitVec.add_comm (BitVec.ofNat 64 _)]
    go_run
    go_return
    exact by simp only [readMemory]; decide

set_option maxRecDepth 65536 in
/-- `FindFork` returns the last common block of a chain and the view. -/
theorem leads_viewFork {a : List BlockHeader} (code : Linked G.p BtcdViewRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 4)] [] (G.deep + 8 + 32) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (lock : Owned G.p.readable G.p.writable 4 (r 10, 4)) (free : readLE m (r 10) 4 = 0#64)
    (view : ViewAt G S (r 10) t l) (chain : ChainAt G S (r 11) a) :
    Leads G.p G.lib ⟨btcdRV64ViewForkBase, r, m⟩
      (Returned G ⟨btcdRV64ViewForkBase, r, m⟩ [(r 2 + 8#64, 16), (r 10, 4)] 0 fun q heap =>
        (∃ c, ForkAt S (r 11) a t l c ∧ q 10 = back S (r 11) (a.length - c)) ∧
          readLE heap (r 10) 4 = 0#64) := by
  go_start 32
  go_run
  go_call leads_viewSearch code with q heap ⟨c, fork, done⟩
  go_run
  go_return
  exact ⟨⟨c, fork, rfl⟩, by simp only [readMemory]; decide⟩

set_option maxRecDepth 65536 in
/-- `NodeByHeight` returns the node at a height, or nil above the last block. -/
theorem leads_viewNode {height : Nat} (code : Linked G.p BtcdViewRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 4)] [] (G.deep + 32) 0)
    (_spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (lock : Owned G.p.readable G.p.writable 4 (r 10, 4)) (free : readLE m (r 10) 4 = 0#64)
    (view : ViewAt G S (r 10) t l) (at11 : r 11 = BitVec.ofNat 64 height)
    (small : height < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64ViewNodeBase, r, m⟩
      (Returned G ⟨btcdRV64ViewNodeBase, r, m⟩ [(r 2 + 8#64, 16), (r 10, 4)] 0 fun q heap =>
        q 10 = (if height < l.length then back S t (l.length - 1 - height) else 0#64) ∧
          readLE heap (r 10) 4 = 0#64) := by
  have own := view.own
  have shown := view.shown
  have size := view.size
  have low := view.chain.low
  go_start 32
  go_run
  rw [height_signed small, toInt_small (by omega), ite_eq_right (by omega)]
  go_run
  rw [height_signed (by omega), toInt_small (by omega), toInt_small (by omega)]
  refine leads_branch (fun less => ?_) fun more => ?_
  · have less : height < l.length := by omega
    have at_ := view.nodes height less
    have shown' := word_shown view.words less
    have own' := view.inner.part (word_part _ less)
    rw [BitVec.add_comm] at at_ shown' own'
    go_run
    rw [height_signed small, ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run 0x76
    rw [count_shift]
    go_run
    go_return
    refine ⟨?_, by simp only [readMemory]; decide⟩
    rw [ite_eq_left less]
  · go_run
    go_return
    refine ⟨?_, by simp only [readMemory]; decide⟩
    rw [ite_eq_right (by omega)]

set_option maxRecDepth 65536 in
/-- `Contains` says whether the view has a node. -/
theorem leads_viewContains {head : BlockHeader} {rest : List BlockHeader}
    (code : Linked G.p BtcdViewRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 4)] [] (G.deep + 32) 0)
    (_spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (lock : Owned G.p.readable G.p.writable 4 (r 10, 4)) (free : readLE m (r 10) 4 = 0#64)
    (view : ViewAt G S (r 10) t l) (chain : ChainAt G S (r 11) (head :: rest)) :
    Leads G.p G.lib ⟨btcdRV64ViewContainsBase, r, m⟩
      (Returned G ⟨btcdRV64ViewContainsBase, r, m⟩ [(r 2 + 8#64, 16), (r 10, 4)] 0 fun q heap =>
        q 10 = (if rest.length < l.length ∧ back S t (l.length - 1 - rest.length) = r 11
          then 1#64 else 0#64) ∧ readLE heap (r 10) 4 = 0#64) := by
  have own := view.own
  have shown := view.shown
  have size := view.size
  have node := chain.1
  have low := view.chain.low
  have low' := node.low
  have own' := node.own
  have shown' := node.shown
  have height := node.height
  go_start 32
  go_run
  rw [height_signed (by omega), toInt_small (by omega), ite_eq_right (by omega)]
  go_run
  rw [height_signed (by omega), toInt_small (by omega), toInt_small (by omega)]
  refine leads_branch (fun less => ?_) fun more => ?_
  · have less : rest.length < l.length := by omega
    have at_ := view.nodes rest.length less
    have shown'' := word_shown view.words less
    have own'' := view.inner.part (word_part _ less)
    rw [BitVec.add_comm] at at_ shown'' own''
    go_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run 116
    rw [count_shift]
    go_run
    go_return
    refine ⟨?_, by simp only [readMemory]; decide⟩
    simp only [seqz_sub, less, true_and]
  · go_run
    go_return
    have other : ¬ ((0#64 - r 11).toNat < 1) := by
      have := node.some
      bv_omega
    rw [ite_eq_right other, ite_eq_right (by omega)]
    exact ⟨rfl, by simp only [readMemory]; decide⟩

end BtcLean.Impl.ISA.RV64.Chain
