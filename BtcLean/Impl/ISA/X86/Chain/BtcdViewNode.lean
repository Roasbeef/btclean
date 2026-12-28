import BtcLean.Impl.ISA.X86.Chain.BtcdViewRead

/-!
  # btcd's NodeByHeight of a view of the block chain on x86-64

  The function takes the lock of the view, reads the element at the height and releases the lock.
  The theorem is for a free lock.

  Checked claims:
  * `leads_viewNode`: NodeByHeight returns the node at the height, or nil above the tip.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given ViewAt back count_shift word_part word_shown)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (height_signed)
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader} {t : Word}
  {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- `NodeByHeight` returns the node at the height `h`, or nil if the view ends below it. -/
theorem leads_viewNode (code : Linked G.p BtcdViewAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0, 4)] [] (G.deep + 48) 0)
    (_spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (lock : Owned (reads G.p) (writes G.p) 4 (r 0, 4)) (free : readLE m (r 0) 4 = 0#64)
    (view : ViewAt G.base S (r 0) t l) {h : Nat} (height : (r 3).setWidth 32 = BitVec.ofNat 32 h)
    (low : h < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64ViewNodeBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ViewNodeBase, r, f, m, fs⟩ [(r 4 + 8#64, 16), (r 0, 4)] 0
        fun q heap => q 0 = (if h < l.length then back S t (l.length - 1 - h) else 0#64) ∧
          readLE heap (r 0) 4 = 0#64) := by
  have own := view.own
  have shown : Shown (reads G.p) _ _ := view.shown
  have size := view.size
  have small := view.chain.low
  xgo_start 40
  xgo_run
  rw [height, toInt_small32 low, ite_eq_right (by omega)]
  xgo_run
  simp only [narrow_ofNat]
  rw [height, toInt_small32 low, toInt_small32 (by omega)]
  refine leads_branch (fun less => ?_) fun more => ?_
  · have less : h < l.length := by omega
    have at_ := view.nodes h less
    have shown' : Shown (reads G.p) _ _ := word_shown view.words less
    have own' := view.inner.part (word_part _ less)
    rw [← count_shift] at at_ shown' own'
    xgo_run 91
    rw [height]
    have wide : BitVec.signExtend 64 (BitVec.ofNat 32 h) = BitVec.ofNat 64 h := by
      rw [← narrow_ofNat]
      exact height_signed low
    rw [wide, ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    xgo_run
    xgo_return
    refine ⟨?_, by simp only [readMemory]; decide⟩
    rw [ite_eq_left less]
  · xgo_run
    xgo_return
    refine ⟨?_, by simp only [readMemory]; decide⟩
    rw [ite_eq_right (by omega)]

end BtcLean.Impl.ISA.X86.Chain
