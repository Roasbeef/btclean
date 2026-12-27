import BtcLean.Impl.ISA.RV64.Chain.BtcdViewRead
import BtcLean.Impl.ISA.X86.Chain.BtcdViewSearch

/-!
  # The questions to a view of the block chain in btcd on x86-64

  Each function takes the lock of the view, looks into the array of the nodes,
  and releases the lock. The theorems are for a free lock.

  Checked claims:
  * `last_word`: the address of the last element of an array of words.
  * `leads_viewTip`: Tip returns the node of the last block.
  * `leads_viewFork`: FindFork returns the last common block of the chain of a
    node and the view.
  * `leads_viewContains`: Contains says whether the view has a node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (ChainAt Given ViewAt back count_pred count_shift word_part word_shown)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (ForkAt count_zero height_signed)
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader} {t : Word}
  {f g : Flags} {fs : Word}

/-- The last element of an array of words, as x86-64 code finds it. -/
theorem last_word (a : Word) (n : Nat) :
    a + BitVec.ofNat 64 (n + 1) <<< 3 + 18446744073709551608#64 =
      a + BitVec.ofNat 64 (8 * n) := by
  rw [count_shift, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 (8 * 1) + 18446744073709551608#64 = 0#64 from rfl, BitVec.add_zero]

set_option maxRecDepth 65536 in
/-- `Tip` returns the node of the last block. -/
theorem leads_viewTip (code : Linked G.p BtcdViewAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0, 4)] [] (G.deep + 48) 0)
    (_spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (lock : Owned (reads G.p) (writes G.p) 4 (r 0, 4)) (free : readLE m (r 0) 4 = 0#64)
    (view : ViewAt G.base S (r 0) t l) :
    Leads G.p G.lib ⟨btcdAMD64ViewTipBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ViewTipBase, r, f, m, fs⟩ [(r 4 + 8#64, 8), (r 0, 4)] 0 fun q heap =>
        q 0 = t ∧ readLE heap (r 0) 4 = 0#64) := by
  have own := view.own
  have shown : Shown (reads G.p) _ _ := view.shown
  have size := view.size
  xgo_start 40
  xgo_run
  obtain _ | ⟨head, rest⟩ := l
  · rw [ite_eq_left (show BitVec.ofNat 64 [].length = 0#64 from rfl)]
    xgo_run
    xgo_return
    exact ⟨view.chain.symm, by simp only [readMemory]; decide⟩
  · have low := view.chain.low
    have last := view.nodes rest.length (by simp)
    have shown' : Shown (reads G.p) _ _ := word_shown view.words (k := rest.length) (by simp)
    have own' := view.inner.part (word_part _ (k := rest.length) (by simp))
    rw [List.length_cons] at low
    rw [ite_eq_right ((count_zero (by rw [List.length_cons]; omega)).not.mpr (by simp))]
    rw [List.length_cons] at last size ⊢
    rw [Nat.add_sub_cancel, Nat.sub_self, back] at last
    rw [← last_word] at last shown' own'
    xgo_run
    xgo_return
    exact by simp only [readMemory]; decide

set_option maxRecDepth 65536 in
/-- `FindFork` returns the last common block of a chain and the view. -/
theorem leads_viewFork {a : List BlockHeader} (code : Linked G.p BtcdViewAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0, 4)] [] (G.deep + 16 + 40) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (lock : Owned (reads G.p) (writes G.p) 4 (r 0, 4)) (free : readLE m (r 0) 4 = 0#64)
    (view : ViewAt G.base S (r 0) t l) (chain : ChainAt G.base S (r 3) a) :
    Leads G.p G.lib ⟨btcdAMD64ViewForkBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ViewForkBase, r, f, m, fs⟩ [(r 4 + 8#64, 16), (r 0, 4)] 0 fun q heap =>
        (∃ c, ForkAt S (r 3) a t l c ∧ q 0 = back S (r 3) (a.length - c)) ∧
          readLE heap (r 0) 4 = 0#64) := by
  xgo_start 32
  xgo_run
  xgo_call leads_viewSearch code with q heap ⟨c, fork, done⟩
  xgo_run
  xgo_return
  exact ⟨⟨c, fork, rfl⟩, by simp only [readMemory]; decide⟩

set_option maxRecDepth 65536 in
/-- `Contains` says whether the view has a node. -/
theorem leads_viewContains {head : BlockHeader} {rest : List BlockHeader}
    (code : Linked G.p BtcdViewAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0, 4)] [] (G.deep + 48) 0)
    (_spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (lock : Owned (reads G.p) (writes G.p) 4 (r 0, 4)) (free : readLE m (r 0) 4 = 0#64)
    (view : ViewAt G.base S (r 0) t l) (chain : ChainAt G.base S (r 3) (head :: rest)) :
    Leads G.p G.lib ⟨btcdAMD64ViewContainsBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ViewContainsBase, r, f, m, fs⟩ [(r 4 + 8#64, 16), (r 0, 4)] 0
        fun q heap =>
        BitVec.setWidth 8 (q 0) = (if rest.length < l.length ∧
          back S t (l.length - 1 - rest.length) = r 3 then 1#8 else 0#8) ∧
            readLE heap (r 0) 4 = 0#64) := by
  have own := view.own
  have shown : Shown (reads G.p) _ _ := view.shown
  have size := view.size
  have node := chain.1
  have low := view.chain.low
  have low' := node.low
  have own' := node.own
  have shown' : Shown (reads G.p) _ _ := node.shown
  have height := node.height
  xgo_start 40
  xgo_run
  simp only [narrow_ofNat, wide_small (show rest.length < 2 ^ 32 by omega)]
  rw [toInt_small32 (by omega), ite_eq_right (by omega)]
  xgo_run
  simp only [narrow_ofNat]
  rw [toInt_small32 (by omega), toInt_small32 (by omega)]
  refine leads_branch (fun less => ?_) fun more => ?_
  · have less : rest.length < l.length := by omega
    have at_ := view.nodes rest.length less
    have shown'' : Shown (reads G.p) _ _ := word_shown view.words less
    have own'' := view.inner.part (word_part _ less)
    rw [← count_shift] at at_ shown'' own''
    xgo_run 91
    rw [height_signed (by omega)]
    xgo_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    xgo_run
    xgo_return
    refine ⟨?_, by simp only [readMemory]; decide⟩
    simp only [less, true_and, eq_comm (a := r 3)]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  · xgo_run
    xgo_return
    have other : ¬ r 3 = 0#64 := node.some
    refine ⟨?_, by simp only [readMemory]; decide⟩
    rw [ite_eq_right other, ite_eq_right (by omega)]
    rfl

end BtcLean.Impl.ISA.X86.Chain
