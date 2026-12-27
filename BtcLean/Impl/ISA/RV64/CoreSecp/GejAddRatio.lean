import BtcLean.Impl.ISA.RV64.CoreSecp.FieldNormalize
import BtcLean.Impl.ISA.RV64.CoreSecp.FieldZero
import BtcLean.Impl.ISA.RV64.CoreSecp.GejDouble
import BtcLean.Impl.ISA.Secp.GroupCalls
import BtcLean.Impl.ISA.Tape.Cone
import Std.Tactic.BVDecide

/-!
  # Adding an affine point with the ratio in Core on RV64

  Checked claims:
  * The linked function `secp256k1_gej_add_ge_var` with a pointer for the ratio gives the sum of
    its two points and the ratio of the third coordinates.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp

/-- The same function with a pointer for the ratio of the third coordinates. -/
def gejAddGeVarRatio : Function where
  entry := 0x6ad4a4
  number := 26
  objects := [{ reg := 11, words := 15, tail := 4, full := true, read := true, written := true },
    { reg := 12, words := 10, tail := 4, full := true, read := true, written := false },
    { reg := 13, words := 5, read := true, written := true }]
  scalars := []
  same := [(10, 11)]
  sp := 2
  frame := 112
  result := none
  kept := saved
  code := gejAddGeVarCode
  pools := [⟨0, 0x9b9c20, [.const 0x3ffffbfffff0bc]⟩,
    ⟨0, 0x9b9c50, [.const 0x9ffff5ffffd9d6]⟩,
    ⟨0, 0xd04a98, [.addr 35 0]⟩,
    ⟨35, 0, [.addr 36 0]⟩]
  callees := [feMulInner.toCallee, feMulInnerSame.toCallee, feSqrInner.toCallee,
    feSqrInnerSame.toCallee, feImplNormalizesToZeroVar.toCallee, feImplNormalizeWeak.toCallee,
    gejDoubleSame.toCallee]
  joins := [(7001310, 0), (7001318, 0), (7001682, 0), (7002100, 0), (7002242, 0)]

read_function gejAddGeVarRatio 4000

private def zero : List Operand := nodes [] ++ [.const 0, .const 0, .const 0, .const 0, .const 0]

private def addLinks : List Link :=
  [.sqr (five 10) (five 39),
    .mul (five 16) (five 39) (five 44),
    .mul (five 21) (five 39) (five 49),
    .mul (five 49) (five 10) (five 54),
    .line (nodes [68, 70, 71, 72, 73]) [(1, five 44), (-1, five 0)],
    .zero 6 (nodes [68, 70, 71, 72, 73]) (.node 79),
    .line (five 74) [(1, five 5), (-1, five 54)],
    .zero 6 (five 74) (.node 81),
    .weak (five 5) (five 83),
    .mul (five 10) (nodes [68, 70, 71, 72, 73]) (five 125),
    .sqr (nodes [68, 70, 71, 72, 73]) (five 130),
    .line (five 135) [(-1, five 130)],
    .mul (five 135) (nodes [68, 70, 71, 72, 73]) (five 140),
    .mul (five 0) (five 135) (five 145),
    .sqr (five 74) (five 150),
    .line (nodes [170, 172, 174, 171, 173]) [(3, five 145), (1, five 150), (1, five 140)],
    .mul (nodes [170, 172, 174, 171, 173]) (five 74) (five 175),
    .mul (five 140) (five 5) (five 180),
    .line (nodes [165, 166, 167, 169, 168]) [(1, five 150), (2, five 145), (1, five 140)],
    .call 25 (nodes (List.range 16)) 0 (nodes (List.range' 88 16)),
    .pick (.node 82) zero (five 88) (five 104),
    .pick (.node 80) (nodes [165, 166, 167, 169, 168]) (five 104) (five 190),
    .pick (.node 38) (five 190) (five 0) (five 211),
    .pick (.node 36) (five 211) (five 16) (five 232),
    .line (five 185) [(1, five 175), (1, five 180)],
    .pick (.node 82) zero (five 93) (five 109),
    .pick (.node 80) (five 185) (five 109) (five 195),
    .pick (.node 38) (five 195) (five 5) (five 216),
    .pick (.node 36) (five 216) (five 21) (five 237),
    .pick (.node 82) zero (five 98) (five 114),
    .pick (.node 80) (five 125) (five 114) (five 200),
    .pick (.node 38) (five 200) (five 10) (five 221),
    .pick (.node 36) (five 221) one (five 242),
    .pick (.node 82) zero (five 83) (five 120),
    .pick (.node 80) (nodes [68, 70, 71, 72, 73]) (five 120) (five 206),
    .pick (.node 38) (five 206) one (five 227),
    .pick (.node 36) (five 227) (five 27) (five 248)]

private def ratioBounds : List Nat := List.replicate 5 (2 ^ 64 - 1)

private theorem addOuts : gejAddGeVarRatio.extract.outs = nodes (List.range' 232 21) := by
  decide +kernel

private theorem addSteps : Extract.programmed gejAddGeVarRatio.extract
    (gejBounds ++ geBounds ++ ratioBounds) 252 addLinks
    [(nodes (List.range' 232 16), gejBounds), (nodes [68, 70, 71, 72, 73], magnitude 8),
      (five 83, magnitude 8)] []
    [⟨25, gejBounds, gejBounds⟩] = true := by decide +kernel

private theorem pickLimbs : Link.picks gejAddGeVarRatio.extract.ops 252 (.node 36) (five 227)
      (five 27) (five 248) = true ∧
    Link.picks gejAddGeVarRatio.extract.ops 252 (.node 38) (five 206) one (five 227) = true ∧
    Link.picks gejAddGeVarRatio.extract.ops 252 (.node 80) (nodes [68, 70, 71, 72, 73]) (five 120)
      (five 206) = true ∧
    Link.picks gejAddGeVarRatio.extract.ops 252 (.node 82) zero (five 83) (five 120) = true := by
  decide +kernel

/-- The function adds an affine point to a point and stores the ratio. -/
theorem gejAddGeVarRatio_adds {F : Calls} (calls : GroupCalls F) :
    AddsWithRatio (gejAddGeVarRatio.extract.eval F) := by
  intro a b c P Q ⟨fitA, pointA⟩ ⟨fitB, pointB⟩ sizeC
  have fitC : Within c ratioBounds := by
    refine List.forall₂_iff_get.mpr ⟨by simp [ratioBounds, sizeC], fun i lt _ => ?_⟩
    have := (c.get ⟨i, lt⟩).isLt
    simp only [ratioBounds, List.get_eq_getElem, List.getElem_replicate] at this ⊢
    omega
  have fit : Within (a ++ b ++ c) (gejBounds ++ geBounds ++ ratioBounds) :=
    Within.append (Within.append fitA fitB) fitC
  have sizeA : a.length = 16 := fitA.length_eq
  have sizeB : b.length = 11 := fitB.length_eq
  have sizeAB : (a ++ b).length = 27 := by rw [List.length_append, sizeA, sizeB]
  have size : (a ++ b ++ c).length = 32 := by rw [List.length_append, sizeAB, sizeC]
  obtain ⟨w, trace, steps, bound, -⟩ := Extract.program addSteps calls.toFieldCalls fit
    (by simpa only [List.forall_mem_singleton] using calls.doubleBounds)
  have result := trace.result
  rw [Extract.result, addOuts] at result
  rw [show row (gejAddGeVarRatio.extract.eval F) 21 (a ++ b ++ c) = _ from result]
  have boundR := bound _ (.head _)
  have boundH := bound _ (.tail _ (.head _))
  have boundY := bound _ (.tail _ (.tail _ (.head _)))
  -- the arguments
  have lastA : w 15 = a.getD 15 0 := by
    rw [trace.arg 15 (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  have lastB : w 26 = b.getD 10 0 := by
    rw [trace.arg 26 (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), sizeA]
  have ax (k : Nat) (le : k + 5 ≤ 16) : coordinate a k = field w (five k) := by
    rw [← coordinate_left (b := b) (by omega), ← coordinate_left (b := c) (by omega),
      coordinate_argument trace (by omega)]
  have bx (k : Nat) (le : k + 5 ≤ 11) : coordinate b k = field w (five (16 + k)) := by
    rw [← coordinate_right (a := a) sizeA, ← coordinate_left (b := c) (by omega),
      coordinate_argument trace (by omega)]
  have smallA : w 15 ≤ 0xffffffff#64 := lastA ▸ of_getD fitA (k := 15) rfl
  have smallB : w 26 ≤ 0xffffffff#64 := lastB ▸ of_getD fitB (k := 10) rfl
  have flag : w 247 = if w 15 = 0 then
      (if w 26 = 0 then (if w 79 = 0 then 0 else (if w 81 = 0 then 1 else w 103)) else w 15)
      else w 26 := by
    tape_cone trace [15, 26, 79, 81, 103] [247]
    bv_decide
  have c36 : w 36 = if w 15 = 0 then 1 else 0 := by
    tape_cone trace [15] [36]
    bv_decide
  have c38 : w 38 = if w 26 = 0 then 1 else 0 := by
    tape_cone trace [26] [38]
    bv_decide
  have c80 : w 80 = if w 79 = 0 then 1 else 0 := by
    tape_cone trace [79] [80]
    bv_decide
  have c82 : w 82 = if w 81 = 0 then 1 else 0 := by
    tape_cone trace [81] [82]
    bv_decide
  have argA : (nodes (List.range 16)).map (·.of w) = a := by
    rw [arguments_words trace (by omega), List.append_assoc, List.take_left' sizeA]
  have xa : coordinate a 0 = field w (five 0) := ax 0 (by decide)
  have ya : coordinate a 5 = field w (five 5) := ax 5 (by decide)
  have za : coordinate a 10 = field w (five 10) := ax 10 (by decide)
  have xb : coordinate b 0 = field w (five 16) := bx 0 (by decide)
  have yb : coordinate b 5 = field w (five 21) := bx 5 (by decide)
  have doubled := (calls.double a P ⟨fitA, pointA⟩).2
  have doubledZ := calls.doubleZ a fitA
  rw [← lastA, xa, ya, za] at pointA
  rw [← lastB, xb, yb] at pointB
  have finite : P ≠ 0 → w 15 = 0 := fun nonzero => by
    by_contra infinite
    rw [ite_eq_right infinite] at pointA
    exact nonzero pointA
  change (IsGej ((nodes (List.range' 232 16)).map (·.of w)) (P + Q) ∧ (P ≠ 0 →
    Within ((five 248).map (·.of w)) (magnitude 8) ∧
    field w (five 242) = coordinate a 10 * field w (five 248)))
  rw [za]
  simp only [addLinks, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, Link.Holds] at steps
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36,
    s37⟩ := steps
  have zeroField : field w zero = 0 := by
    simp [field, zero, nodes, Operand.of, element, limbs]
  have oneField : field w one = 1 := by
    simp [field, one, Operand.of, element, limbs]
  simp only [Operand.of, c36, c38, c80, c82, zeroField, oneField]
    at s6 s8 s21 s22 s23 s24 s26 s27 s28 s29 s30 s31 s32 s33 s34 s35 s36 s37
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat] at s5 s7 s12 s16 s19 s25
  -- the double of the first point
  have same : (nodes (List.range' 88 16)).map (·.of w) = Secp.row (F 25) 16 a := by
    rw [s20, argA, Secp.row, List.range_eq_range']
    rfl
  rw [← same] at doubled doubledZ
  have dbl : if w 103 = 0 then
      Jacobian (field w (five 88)) (field w (five 93)) (field w (five 98)) (P + P)
      else P + P = 0 := doubled
  have dblZ : field w (five 98) = field w (five 5) * field w (five 10) := by
    rw [← ya, ← za]
    exact doubledZ
  -- the words of the ratio
  have p36 := pick_words trace pickLimbs.1
  have p38 := pick_words trace pickLimbs.2.1
  have p80 := pick_words trace pickLimbs.2.2.1
  have p82 := pick_words trace pickLimbs.2.2.2
  have node (i : Nat) : (Operand.node i).of w = w i := rfl
  simp only [node, c36, c38, c80, c82] at p36 p38 p80 p82
  have oneBound : Within (one.map (·.of w)) (magnitude 8) := by
    change Within [1#64, 0#64, 0#64, 0#64, 0#64] (magnitude 8)
    exact .cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide)
      (.cons (by decide) .nil))))
  have zeroBound : Within (zero.map (·.of w)) (magnitude 8) := by
    change Within [0#64, 0#64, 0#64, 0#64, 0#64] (magnitude 8)
    exact .cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide)
      (.cons (by decide) .nil))))
  have point : Within ((nodes (List.range' 232 16)).map (·.of w)) gejBounds := boundR
  suffices IsGej ((nodes (List.range' 232 16)).map (·.of w)) (P + Q) ∧ (w 15 = 0 →
      Within ((five 248).map (·.of w)) (magnitude 8) ∧
      field w (five 242) = field w (five 10) * field w (five 248)) from
    ⟨this.1, fun nonzero => this.2 (finite nonzero)⟩
  change (Within _ gejBounds ∧ if w 247 = 0 then Jacobian (field w (five 232))
    (field w (five 237)) (field w (five 242)) (P + Q) else P + Q = 0) ∧ _
  rw [flag]
  by_cases infA : w 15 = 0
  swap
  · -- the first point is at infinity
    refine ⟨⟨point, ?_⟩, fun zero => absurd zero infA⟩
    rw [ite_eq_right infA] at pointA ⊢
    simp only [infA, ite_false, ite_true] at s24 s29 s33
    subst pointA
    rw [zero_add, s24, s29, s33]
    by_cases infB : w 26 = 0
    · rw [ite_eq_left infB] at pointB ⊢
      obtain ⟨h, eq⟩ := pointB
      exact ⟨_, _, h, eq, by ring, by ring, one_ne_zero⟩
    · rwa [ite_eq_right infB] at pointB ⊢
  rw [ite_eq_left infA]
  rw [ite_eq_left infA] at pointA
  simp only [infA, ite_true, ite_false, BitVec.reduceEq] at s24 s29 s33 s37 p36
  by_cases infB : w 26 = 0
  swap
  · -- the second point is at infinity
    rw [ite_eq_right infB] at pointB ⊢
    simp only [infB, ite_false, ite_true] at s23 s28 s32 s36 p38
    subst pointB
    refine ⟨⟨point, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
    · rw [ite_eq_left infA, add_zero, s24, s23, s29, s28, s33, s32]
      exact pointA
    · rw [p36, p38]
      exact oneBound
    · rw [s33, s32, s37, s36, mul_one]
  rw [ite_eq_left infB] at pointB ⊢
  simp only [infB, ite_true, ite_false, BitVec.reduceEq] at s23 s28 s32 s36 p38
  obtain ⟨hQ, eqQ⟩ := pointB
  have point' : Jacobian (field w (five 16)) (field w (five 21)) 1 Q :=
    ⟨_, _, hQ, eqQ, by ring, by ring, one_ne_zero⟩
  rw [s24, s23, s29, s28, s33, s32, s37, s36]
  have ratioWords : (five 248).map (·.of w) = (five 206).map (·.of w) := by rw [p36, p38]
  rw [ratioWords]
  have u : field w (nodes [68, 70, 71, 72, 73]) =
      field w (five 16) * field w (five 10) ^ 2 - field w (five 0) * 1 ^ 2 := by
    rw [s5, s2, s1]
    ring
  have v : -field w (five 74) =
      field w (five 21) * field w (five 10) ^ 3 - field w (five 5) * 1 ^ 3 := by
    rw [s7, s4, s3, s1]
    ring
  by_cases hu : field w (nodes [68, 70, 71, 72, 73]) = 0
  · -- equal first coordinates
    have h79 : w 79 = 1 := by rw [s6, ite_eq_left hu]
    simp only [h79, BitVec.reduceEq, ite_false, ite_true] at s22 s27 s31 s35 p80 ⊢
    have cases := pointA.same point' (by
      have := u
      rw [hu] at this
      linear_combination -this)
    by_cases hv : field w (five 74) = 0
    · have h81 : w 81 = 1 := by rw [s8, ite_eq_left hv]
      simp only [h81, BitVec.reduceEq, ite_false, ite_true] at s21 s26 s30 s34 p82 ⊢
      have eq : P = Q := cases.1 (by
        have := v
        rw [hv, neg_zero] at this
        linear_combination -this)
      refine ⟨⟨point, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
      · rw [s22, s21, s27, s26, s31, s30, ← eq]
        exact dbl
      · rw [p80, p82]
        exact boundY
      · rw [s31, s30, s35, s34, s9, dblZ, mul_comm]
    · have h81 : w 81 = 0 := by rw [s8, ite_eq_right hv]
      simp only [h81, ite_true, BitVec.reduceEq, ite_false] at s30 s34 p82 ⊢
      refine ⟨⟨point, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
      · refine cases.2 fun eq => hv ?_
        have := v
        rw [eq, one_pow, mul_one, sub_self, neg_eq_zero] at this
        exact this
      · rw [p80, p82]
        exact zeroBound
      · rw [s31, s30, s35, s34, mul_zero]
  · -- the general case
    have h79 : w 79 = 0 := by rw [s6, ite_eq_right hu]
    simp only [h79, ite_true, BitVec.reduceEq, ite_false] at s22 s27 s31 s35 p80 ⊢
    refine ⟨⟨point, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
    · rw [s22, s27, s31]
      refine pointA.add point' u v hu ?_ ?_ (by rw [s10]; ring)
      · rw [s19, s15, s14, s13, s12, s11]
        ring
      · rw [s25, s17, s18, s16, s19, s15, s14, s13, s12, s11]
        ring
    · rw [p80]
      exact boundH
    · rw [s31, s35, s10]

end BtcLean.Impl.ISA.RV64.CoreSecp
