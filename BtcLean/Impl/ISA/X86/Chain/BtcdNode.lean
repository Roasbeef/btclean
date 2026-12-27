import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.X86.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf

/-!
  # The methods of a block node in btcd on x86-64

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

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt skipHeight skipHeight_lt count_le Given NodeAt)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {h : BlockHeader} {n : Nat}
  {l : List BlockHeader} {f : Flags} {fs : Word}

/-- A field of 32 bits in a register. -/
private theorem field_word (low : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  rw [narrow_ofNat, wide_small low]

/-- One less than a word of 32 bits. -/
theorem less_one (y : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 y + 18446744073709551615#64) = y - 1#32 := by
  rw [BitVec.setWidth_add _ _ (by decide), narrow_wide, BitVec.sub_eq_add_neg]
  rfl

/-- The code subtracts one with LEA. -/
theorem less_one_of (low : n < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n + 18446744073709551615#64) =
      BitVec.ofNat 32 n - 1#32 := by
  rw [← wide_small low, less_one]

private theorem lowest_word (low : n < 2 ^ 31) :
    BitVec.ofNat 32 n - 1#32 &&& BitVec.ofNat 32 n = BitVec.ofNat 32 (n &&& (n - 1)) := by
  have le : n &&& (n - 1) ≤ n := Nat.and_le_left
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · decide
  have less : BitVec.ofNat 32 n - 1#32 = BitVec.ofNat 32 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [less, BitVec.toNat_and, Nat.and_comm, toNat_small32 (by omega), toNat_small32 (by omega),
    toNat_small32 (by omega)]

/-- The code computes the height of the ancestor. -/
theorem skip_bits (low : n < 2 ^ 31) :
    (BitVec.ofNat 32 n - 1#32 &&& BitVec.ofNat 32 n) - 1#32 &&&
      (BitVec.ofNat 32 n - 1#32 &&& BitVec.ofNat 32 n) = BitVec.ofNat 32 (skipHeight n) := by
  have le : n &&& (n - 1) ≤ n := Nat.and_le_left
  rw [lowest_word low, lowest_word (by omega)]
  rfl

/-- The code subtracts a distance from a height. -/
private theorem behind_bits {d : Nat} (low : n < 2 ^ 31) (le : d ≤ n) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 d = BitVec.ofNat 32 (n - d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_small32 (by omega), toNat_small32 (by omega),
    toNat_small32 (by omega)]
  omega

set_option maxRecDepth 65536 in
/-- `Height` returns the height. -/
theorem leads_nodeHeight (code : Linked G.p BtcdHeaderAMD64.image m)
    (ready : Ready G S r m [] [] 0 0) (node : NodeAt G.base S (r 0) h n) :
    Leads G.p G.lib ⟨btcdAMD64NodeHeightBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64NodeHeightBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 n) := by
  have own := node.own
  have shown : Shown (reads G.p) 8 (r 0, 120) := node.shown
  have height := node.height
  have low := node.low
  xgo_leaf
  xgo_run
  xgo_return
  exact field_word (by omega)

set_option maxRecDepth 65536 in
/-- `Bits` returns the compact target. -/
theorem leads_nodeBits (code : Linked G.p BtcdHeaderAMD64.image m)
    (ready : Ready G S r m [] [] 0 0) (node : NodeAt G.base S (r 0) h n) :
    Leads G.p G.lib ⟨btcdAMD64NodeBitsBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64NodeBitsBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 h.bits.toNat) := by
  have own := node.own
  have shown : Shown (reads G.p) 8 (r 0, 120) := node.shown
  have bits := node.bits
  xgo_leaf
  xgo_run
  xgo_return
  exact field_word h.bits.toNat_lt

set_option maxRecDepth 65536 in
/-- `Timestamp` returns the time. -/
theorem leads_nodeTimestamp (code : Linked G.p BtcdHeaderAMD64.image m)
    (ready : Ready G S r m [] [] 0 0) (node : NodeAt G.base S (r 0) h n) :
    Leads G.p G.lib ⟨btcdAMD64NodeTimestampBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64NodeTimestampBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 h.time.toNat) := by
  have own := node.own
  have shown : Shown (reads G.p) 8 (r 0, 120) := node.shown
  have time := node.time
  xgo_leaf
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- `Parent` returns an interface value. -/
theorem leads_nodeParent (code : Linked G.p BtcdHeaderAMD64.image m)
    (ready : Ready G S r m [] [] 0 0) (chain : ChainAt G.base S (r 0) (h :: l)) :
    Leads G.p G.lib ⟨btcdAMD64NodeParentBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64NodeParentBase, r, f, m, fs⟩ [] 0 fun q _ =>
        CtxAt G S (q 0) (q 3) l) := by
  have own := chain.1.own
  have shown : Shown (reads G.p) 8 (r 0, 120) := chain.1.shown
  have next := chain.2.1
  xgo_leaf
  xgo_run
  refine leads_branch (fun nil => ?_) fun some => ?_
  · xgo_run
    xgo_return
    exact ⟨nil ▸ next, by rw [ite_eq_left (next.nil_iff.mp nil)]⟩
  · xgo_run
    xgo_return
    exact ⟨next, by rw [ite_eq_right (next.nil_iff.not.mp some)]⟩

set_option maxRecDepth 65536 in
/-- The loop of `Ancestor` goes from the node at RAX to height `t`. -/
theorem leads_ancestor {post : State → Prop} (code : Linked G.p BtcdHeaderAMD64.image m)
    (still : Still S.I S.start m) {t : Nat} (chain : ChainAt G.base S (r 0) l) (lt : t < l.length)
    (goal : r 1 = BitVec.ofNat 64 t) (forward : Forward r)
    (next : ∀ q g, ChainAt G.base S (q 0) (l.drop (l.length - 1 - t)) →
      Keeps [4, 5, 14, 46, 47] q r → Forward q → Leads G.p G.lib ⟨0x7a2793#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7a27ab#64, r, f, m, fs⟩ post := by
  induction len : l.length using Nat.strongRecOn generalizing l r f with
  | _ k ih =>
    obtain _ | ⟨head, rest⟩ := l
    · cases lt
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown : Shown (reads G.p) 8 (r 0, 120) := node.shown
    have height := node.height
    have low := node.low
    rw [List.length_cons] at lt
    xgo_run
    rw [ite_eq_right node.some]
    xgo_run
    simp only [narrow_ofNat, wide_small (show rest.length < 2 ^ 32 by omega)]
    refine leads_branch (fun found => ?_) fun other => ?_
    · have : rest.length = t := by
        have := congrArg BitVec.toNat found
        rwa [toNat_small32 (by omega), toNat_small32 (by omega)] at this
      refine next _ _ ?_ (by x_keeps) (by x_side)
      simp only [List.length_cons, this, Nat.add_sub_cancel, Nat.sub_self, List.drop_zero, ↓readPut]
      exact chain
    have above : t < rest.length := by
      have : rest.length ≠ t := fun same => other (by rw [same])
      omega
    have step : (head :: rest).length - 1 - t = rest.length - t := by simp
    have behind : rest.drop (rest.length - 1 - t) =
        (head :: rest).drop ((head :: rest).length - 1 - t) := by
      rw [step, show rest.length - t = rest.length - 1 - t + 1 by omega, List.drop_succ_cons]
    xgo_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · xgo_run 43
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g done kept clear => next q g (behind ▸ done) (by x_keeps) clear) rfl
      · exact up
      · exact goal
    xgo_run
    simp only [less_one, narrow_ofNat, less_one_of (show rest.length < 2 ^ 32 by omega),
      skip_bits (show rest.length < 2 ^ 31 by omega)]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [toInt_small32 (by omega), toInt_small32 (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      xgo_run 43
      refine ih _ ?_ (l := (head :: rest).drop (rest.length - skipHeight rest.length)) ?_ ?_ ?_
        (by x_side) (fun q g done kept clear => next q g ?_ (by x_keeps) clear) rfl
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
    · xgo_run 43
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g done kept clear => next q g (behind ▸ done) (by x_keeps) clear) rfl
      · exact up
      · exact goal

set_option maxRecDepth 65536 in
/-- `RelativeAncestorCtx` returns the ancestor `d` blocks behind the node. -/
theorem leads_nodeRelative (code : Linked G.p BtcdHeaderAMD64.image m)
    (ready : Ready G S r m [] [] 0 0) (chain : ChainAt G.base S (r 0) (h :: l)) {d : Nat}
    (few : d < 2 ^ 31) (distance : r 3 = BitVec.ofNat 64 d) :
    Leads G.p G.lib ⟨btcdAMD64NodeRelativeBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64NodeRelativeBase, r, f, m, fs⟩ [] 0 fun q _ =>
        CtxAt G S (q 0) (q 3) ((h :: l).drop d)) := by
  have own := chain.1.own
  have shown : Shown (reads G.p) 8 (r 0, 120) := chain.1.shown
  have height := chain.1.height
  have low := chain.1.low
  xgo_leaf
  xgo_run
  simp only [narrow_ofNat, wide_small (show l.length < 2 ^ 32 by omega)]
  by_cases le : d ≤ l.length
  · rw [behind_bits (by omega) le, ite_eq_right (by rw [toInt_small32 (by omega)]; omega)]
    xgo_run
    simp only [narrow_ofNat, wide_small (show l.length - d < 2 ^ 32 by omega)]
    rw [ite_eq_left (by rw [toInt_small32 (by omega), toInt_small32 (by omega)]; omega)]
    refine leads_ancestor code still (l := h :: l) (t := l.length - d) ?_ (by simp; omega) ?_
      (by x_side) fun q g done kept clear' => ?_
    · exact chain
    · rfl
    rw [show (h :: l).length - 1 - (l.length - d) = d by simp; omega] at done
    xgo_run
    refine leads_branch (fun nil => ?_) fun some => ?_
    · xgo_run
      xgo_return
      exact ⟨nil ▸ done, by rw [ite_eq_left (done.nil_iff.mp nil)]⟩
    · xgo_run
      xgo_return
      exact ⟨done, by rw [ite_eq_right (done.nil_iff.not.mp some)]⟩
  · rw [ite_eq_left (by
      rw [BitVec.toInt_neg_iff, BitVec.toNat_sub, toNat_small32 (by omega),
        toNat_small32 (by omega)]
      omega)]
    xgo_run
    xgo_return
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Chain
