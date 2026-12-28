import BtcLean.Impl.ISA.RV64.Chain.MostWork.Selecting
import BtcLean.Impl.ISA.RV64.Chain.Received.Counted
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode

/-!
  # The numbers of a block in the loop of `ReceivedBlockTransactions` of Core on RV64

  Checked claims:
  * `leads_receivedUpdate`: the loop sets the number of transactions up to the block and gives
    the block the next sequence number.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell chainman x prev old seq ntx : Word}
  {u : Nat → Word} {m : Memory} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- For the block in S1, `ReceivedBlockTransactions` sets the number of transactions up to the
block to its own number plus the number up to its parent, and gives it the next sequence
number. The stored number is zero, or it is correct already. -/
theorem leads_receivedUpdate {T : Word → Word} (host : Host p lib cell m) (code : ChainCode p m)
    (u9 : u 9 = x) (u13 : u 13 = old) (u19 : u 19 = chainman + 4096#64)
    (entry : Owned p.readable p.writable 8 (x, 152))
    (count : Owned p.readable p.writable 4 (chainman + 3220#64, 4))
    (apart : Apart (x, 152) (chainman + 3220#64, 4))
    (own : readLE m (x + 72#64) 4 = ntx) (up : readLE m (x + 8#64) 8 = prev)
    (parent : prev ≠ 0#64 → Shown p.readable 8 (prev + 80#64, 8) ∧
      readLE m (prev + 80#64) 8 = T prev)
    (settled : old = 0#64 ∨ old = countAt (fun _ => ntx) (fun _ => prev) T x)
    (value : readLE m (chainman + 3220#64) 4 = seq)
    (next : ∀ (v : Nat → Word) (fin : Memory),
      Changes [(x + 80#64, 8), (x + 140#64, 4), (chainman + 3220#64, 4)] m fin →
      readLE fin (x + 80#64) 8 = countAt (fun _ => ntx) (fun _ => prev) T x →
      readLE fin (x + 140#64) 4 = seq →
      readLE fin (chainman + 3220#64) 4 = ((seq.setWidth 32) + 1#32).setWidth 64 →
      v 10 = u 24 → v 11 = u 21 → Keeps [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
        v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 620#64, v, fin⟩ post) :
    Leads p lib ⟨coreRV64ReceivedBlockBase + 466#64, u, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .receivedBlock
  have nx : readLE m (x + 72#64) 4 = ntx := own
  have small : (ntx.setWidth 32).setWidth 64 = ntx := by rw [← own, clip_four]
  have low : BitVec.signExtend 64 (BitVec.setWidth 32 ntx) <<< 32 >>> 32 = ntx := by
    have signed (w : BitVec 32) : w.signExtend 64 <<< 32 >>> 32 = w.setWidth 64 := by bv_decide
    rw [signed, small]
  suffices go : ∀ v : Nat → Word, v 15 = countAt (fun _ => ntx) (fun _ => prev) T x → v 9 = x →
      v 19 = chainman + 4096#64 → Keeps [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
        v u → Leads p lib ⟨coreRV64ReceivedBlockBase + 598#64, v, m⟩ post by
    have alone (none : prev = 0#64) : countAt (fun _ => ntx) (fun _ => prev) T x = ntx := by
      rw [countAt, ite_eq_left none, BitVec.add_zero]
    have summed (some : prev ≠ 0#64) :
        countAt (fun _ => ntx) (fun _ => prev) T x = ntx + T prev := by
      rw [countAt, ite_eq_right some]
    rv_run code'
    refine leads_branch (fun first => ?_) fun old' => ?_
    · rv_run code'
      refine leads_branch (fun none => ?_) fun some => ?_
      · exact go _ (by rw [alone none]; rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
      · have ⟨shown, above⟩ := parent some
        rv_run code' 598
        exact go _ (by rw [summed some]; rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    · have correct := settled.resolve_left old'
      rv_run code'
      refine leads_branch (fun none => ?_) fun some => ?_
      · rw [alone none] at correct
        rv_run code'
        refine leads_branch (fun _ => ?_) fun wrong => absurd (correct.trans low.symm) wrong
        exact go _ (by
          rw [alone none]
          refine Eq.trans ?_ low
          rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
      · have ⟨shown, above⟩ := parent some
        rw [summed some] at correct
        rv_run code'
        refine leads_branch (fun _ => ?_) fun wrong =>
          absurd (correct.trans (congrArg (· + T prev) low.symm)) wrong
        exact go _ (by
          rw [summed some]
          refine Eq.trans
            (b := BitVec.signExtend 64 (BitVec.setWidth 32 ntx) <<< 32 >>> 32 + T prev)
            (by rv_fact) (by rw [low])) (by rv_fact) (by rv_fact) (by rv_keeps)
  intro v total v9 v19 kept
  have code' := code.chain .receivedBlock
  have narrow : (seq.setWidth 32).setWidth 64 = seq := by rw [← value, clip_four]
  have trim (w : BitVec 32) : (w.signExtend 64 >>> 0).setWidth 32 = w := by bv_decide
  have one (w : BitVec 32) : (w.signExtend 64 + 1#64).setWidth 32 = w + 1#32 := by bv_decide
  rv_run code' 620
  refine next _ _ (((Changes.store (off := 0) (.head _) (by decide) (by simp) _ _).trans
      (Changes.store (off := 0) (.tail _ (.tail _ (.head _))) (by decide) (by simp) _ _)).trans
      (Changes.store (off := 0) (.tail _ (.head _)) (by decide) (by simp) _ _))
    (by rv_fact)
    (by
      refine Eq.trans (b := BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.signExtend 64 (BitVec.setWidth 32 seq) >>> 0))) (by rv_fact) ?_
      rw [trim, narrow])
    (by
      refine Eq.trans (b := BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.signExtend 64
        (BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.setWidth 32 seq) + 1#64)) >>> 0)))
        (by rv_fact) ?_
      rw [trim, one])
    (by rv_fact) (by rv_fact) (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
