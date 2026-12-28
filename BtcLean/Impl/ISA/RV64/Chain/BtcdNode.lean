import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf

/-!
  # The methods of a block node in btcd on RV64

  The header checks read the block index through the interface HeaderCtx. Its
  methods for a blockNode return fields of the node. RelativeAncestorCtx follows
  the parents and the pointers to earlier ancestors.

  Checked claims:
  * `leads_nodeHeight`, `leads_nodeBits`, `leads_nodeTimestamp`: the results are
    the height, the compact target and the time of the block.
  * `leads_nodeParent`: the result is the chain without its last block.
  * `leads_ancestor`: the loop of Ancestor finds the block at any height.
  * `leads_nodeRelative`: the result is the chain without its last `d` blocks.
    It is nil if the chain is too short.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {h : BlockHeader} {n : Nat}
  {l : List BlockHeader}

/-- A height is its own sign extension. -/
theorem height_signed (low : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  have small : (BitVec.setWidth 32 (BitVec.ofNat 64 n)).toNat = n := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_of_lt (by omega), small,
    BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  omega

private theorem lowest_word (low : n < 2 ^ 31) :
    BitVec.ofNat 64 n + 18446744073709551615#64 &&& BitVec.ofNat 64 n =
      BitVec.ofNat 64 (n &&& (n - 1)) := by
  have le : n &&& (n - 1) ≤ n := Nat.and_le_left
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · decide
  have less : BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [less, BitVec.toNat_and, Nat.and_comm]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := n - 1) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- The code computes the height of the ancestor. -/
theorem skip_word (low : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32
      ((BitVec.ofNat 64 n + 18446744073709551615#64 &&& BitVec.ofNat 64 n) +
          18446744073709551615#64 &&&
        (BitVec.ofNat 64 n + 18446744073709551615#64 &&& BitVec.ofNat 64 n))) =
      BitVec.ofNat 64 (skipHeight n) := by
  have le : n &&& (n - 1) ≤ n := Nat.and_le_left
  have le' : skipHeight n ≤ n &&& (n - 1) := Nat.and_le_left
  rw [lowest_word low, lowest_word (by omega)]
  exact height_signed (by unfold skipHeight at le'; omega)

set_option maxRecDepth 65536 in
/-- `Height` returns the height. -/
theorem leads_nodeHeight (code : Linked G.p BtcdHeaderRV64.image m)
    (ready : Ready G S r m [] [] 0 0) (node : NodeAt G S (r 10) h n) :
    Leads G.p G.lib ⟨btcdRV64NodeHeightBase, r, m⟩
      (Returned G ⟨btcdRV64NodeHeightBase, r, m⟩ [] 0 fun q _ => q 10 = BitVec.ofNat 64 n) := by
  have own := node.own
  have shown := node.shown
  have height := node.height
  have low := node.low
  go_leaf
  go_run
  go_return
  exact height_signed (by omega)

set_option maxRecDepth 65536 in
/-- `Bits` returns the compact target. -/
theorem leads_nodeBits (code : Linked G.p BtcdHeaderRV64.image m)
    (ready : Ready G S r m [] [] 0 0) (node : NodeAt G S (r 10) h n) :
    Leads G.p G.lib ⟨btcdRV64NodeBitsBase, r, m⟩
      (Returned G ⟨btcdRV64NodeBitsBase, r, m⟩ [] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 h.bits.toNat) := by
  have own := node.own
  have shown := node.shown
  have bits := node.bits
  go_leaf
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- `Timestamp` returns the time. -/
theorem leads_nodeTimestamp (code : Linked G.p BtcdHeaderRV64.image m)
    (ready : Ready G S r m [] [] 0 0) (node : NodeAt G S (r 10) h n) :
    Leads G.p G.lib ⟨btcdRV64NodeTimestampBase, r, m⟩
      (Returned G ⟨btcdRV64NodeTimestampBase, r, m⟩ [] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 h.time.toNat) := by
  have own := node.own
  have shown := node.shown
  have time := node.time
  go_leaf
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- `Parent` returns an interface value. -/
theorem leads_nodeParent (code : Linked G.p BtcdHeaderRV64.image m)
    (ready : Ready G S r m [] [] 0 0) (chain : ChainAt G S (r 10) (h :: l)) :
    Leads G.p G.lib ⟨btcdRV64NodeParentBase, r, m⟩
      (Returned G ⟨btcdRV64NodeParentBase, r, m⟩ [] 0 fun q _ =>
        CtxAt G S (q 10) (q 11) l) := by
  have own := chain.1.own
  have shown := chain.1.shown
  have next := chain.2.1
  go_leaf
  go_run
  refine leads_branch (fun nil => ?_) fun some => ?_
  · go_run
    go_return
    exact ⟨nil ▸ next, by rw [ite_eq_left (next.nil_iff.mp nil)]⟩
  · go_run
    go_return
    exact ⟨next, by rw [ite_eq_right (next.nil_iff.not.mp some)]⟩

/-- The code subtracts a distance from a height. -/
theorem behind_word {d : Nat} (low : n < 2 ^ 31) (le : d ≤ n) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n - BitVec.ofNat 64 d)) =
      BitVec.ofNat 64 (n - d) := by
  rw [← height_signed (n := n - d) (by omega)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A distance beyond the first block gives a negative height. -/
theorem behind_neg {d : Nat} (low : n < d) (few : d < 2 ^ 31) :
    (BitVec.signExtend 64
      (BitVec.setWidth 32 (BitVec.ofNat 64 n - BitVec.ofNat 64 d))).toInt < 0 := by
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_neg_iff]
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The loop of `Ancestor` goes from the node at X10 to height `t`. -/
theorem leads_ancestor {post : Btcd.RiscV.State → Prop} (code : Linked G.p BtcdHeaderRV64.image m)
    (still : Still S.I S.start m) {t : Nat} (chain : ChainAt G S (r 10) l) (lt : t < l.length)
    (goal : r 6 = BitVec.ofNat 64 t)
    (next : ∀ q, ChainAt G S (q 5) (l.drop (l.length - 1 - t)) →
      Keeps [1, 2, 27] q r → Leads G.p G.lib ⟨0x2dd25e#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2dd27a#64, r, m⟩ post := by
  induction len : l.length using Nat.strongRecOn generalizing l r with
  | _ k ih =>
    obtain _ | ⟨head, rest⟩ := l
    · cases lt
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown := node.shown
    have height := node.height
    have low := node.low
    rw [List.length_cons] at lt
    go_run
    rw [ite_eq_right node.some]
    go_run
    rw [height_signed (by omega)] at *
    refine leads_branch (fun found => ?_) fun other => ?_
    · have : rest.length = t := by
        have := congrArg BitVec.toNat found
        simp only [BitVec.toNat_ofNat] at this
        omega
      go_run 22
      refine next _ ?_ (by rv_keeps)
      simp only [List.length_cons, this, Nat.add_sub_cancel, Nat.sub_self, List.drop_zero, ↓readPut]
      exact chain
    have above : t < rest.length := by
      have : rest.length ≠ t := fun same => other (by rw [same])
      omega
    have step : (head :: rest).length - 1 - t = rest.length - t := by simp
    go_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · go_run 50
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q ?_ (by rv_keeps)) rfl
      · exact up
      · exact goal
      · rw [step, show rest.length - t = rest.length - 1 - t + 1 by omega, List.drop_succ_cons]
        exact done
    go_run
    rw [skip_word (by omega)]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [count_le (by omega) (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      go_run 50
      refine ih _ ?_ (l := (head :: rest).drop (rest.length - skipHeight rest.length)) ?_ ?_ ?_
        (fun q done kept => next q ?_ (by rv_keeps)) rfl
      · rw [← len, List.length_drop]
        simp only [List.length_cons]
        omega
      · exact there
      · rw [List.length_drop, List.length_cons]
        omega
      · exact goal
      · rw [List.length_drop, List.drop_drop, List.length_cons] at done
        rw [step]
        convert done using 2
        omega
    · go_run 50
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q ?_ (by rv_keeps)) rfl
      · exact up
      · exact goal
      · rw [step, show rest.length - t = rest.length - 1 - t + 1 by omega, List.drop_succ_cons]
        exact done

set_option maxRecDepth 65536 in
/-- `RelativeAncestorCtx` returns the ancestor `d` blocks behind the node. -/
theorem leads_nodeRelative (code : Linked G.p BtcdHeaderRV64.image m)
    (ready : Ready G S r m [] [] 0 0) (chain : ChainAt G S (r 10) (h :: l)) {d : Nat}
    (few : d < 2 ^ 31) (distance : r 11 = BitVec.ofNat 64 d) :
    Leads G.p G.lib ⟨btcdRV64NodeRelativeBase, r, m⟩
      (Returned G ⟨btcdRV64NodeRelativeBase, r, m⟩ [] 0 fun q _ =>
        CtxAt G S (q 10) (q 11) ((h :: l).drop d)) := by
  have own := chain.1.own
  have shown := chain.1.shown
  have height := chain.1.height
  have low := chain.1.low
  go_leaf
  go_run
  rw [height_signed (by omega)] at *
  by_cases le : d ≤ l.length
  · rw [behind_word (by omega) le]
    have pos : ¬(BitVec.ofNat 64 (l.length - d)).toInt < 0 := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
      omega
    rw [ite_eq_right pos]
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by omega))]
    refine leads_ancestor code still (l := h :: l) (t := l.length - d) ?_ (by simp; omega) ?_
      fun q done kept => ?_
    · exact chain
    · rfl
    rw [show (h :: l).length - 1 - (l.length - d) = d by simp; omega] at done
    go_run
    refine leads_branch (fun nil => ?_) fun some => ?_
    · go_run
      go_return
      exact ⟨nil ▸ done, by rw [ite_eq_left (done.nil_iff.mp nil)]⟩
    · go_run
      go_return
      exact ⟨done, by rw [ite_eq_right (done.nil_iff.not.mp some)]⟩
  · rw [ite_eq_left (behind_neg (by omega) few)]
    go_run
    go_return
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Chain
