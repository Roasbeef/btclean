import BtcLean.Impl.ISA.RV64.CoreSecp.FieldNormalize
import BtcLean.Impl.ISA.RV64.CoreSecp.FieldZero
import BtcLean.Impl.ISA.RV64.CoreSecp.GejDouble
import BtcLean.Impl.ISA.Secp.GroupCalls
import BtcLean.Impl.ISA.Tape.Cone
import Std.Tactic.BVDecide

/-!
  # Adding an affine point in Core on RV64

  Checked claims:
  * The linked function `secp256k1_gej_add_ge_var` gives the sum of its two points.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp

/-- The function `secp256k1_gej_add_ge_var`. -/
def gejAddGeVar : Function where
  entry := 0x6ad4a4
  number := 26
  objects := [{ reg := 11, words := 15, tail := 4, full := true, read := true, written := true },
    { reg := 12, words := 10, tail := 4, full := true, read := true, written := false }]
  scalars := []
  same := [(10, 11), (13, 0)]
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

read_function gejAddGeVar 4000

private def zero : List Operand := nodes [] ++ [.const 0, .const 0, .const 0, .const 0, .const 0]

private def addLinks : List Link :=
  [.sqr (five 10) (five 34),
    .mul (five 16) (five 34) (five 39),
    .mul (five 21) (five 34) (five 44),
    .mul (five 44) (five 10) (five 49),
    .line (nodes [63, 65, 66, 67, 68]) [(1, five 39), (-1, five 0)],
    .zero 6 (nodes [63, 65, 66, 67, 68]) (.node 74),
    .line (five 69) [(1, five 5), (-1, five 49)],
    .zero 6 (five 69) (.node 76),
    .mul (five 10) (nodes [63, 65, 66, 67, 68]) (five 110),
    .sqr (nodes [63, 65, 66, 67, 68]) (five 115),
    .line (five 120) [(-1, five 115)],
    .mul (five 120) (nodes [63, 65, 66, 67, 68]) (five 125),
    .mul (five 0) (five 120) (five 130),
    .sqr (five 69) (five 135),
    .line (nodes [155, 157, 159, 156, 158]) [(3, five 130), (1, five 135), (1, five 125)],
    .mul (nodes [155, 157, 159, 156, 158]) (five 69) (five 160),
    .mul (five 125) (five 5) (five 165),
    .line (nodes [150, 151, 152, 154, 153]) [(1, five 135), (2, five 130), (1, five 125)],
    .call 25 (nodes (List.range 16)) 0 (nodes (List.range' 78 16)),
    .pick (.node 77) zero (five 78) (five 94),
    .pick (.node 75) (nodes [150, 151, 152, 154, 153]) (five 94) (five 175),
    .pick (.node 33) (five 175) (five 0) (five 191),
    .pick (.node 31) (five 191) (five 16) (five 207),
    .line (five 170) [(1, five 160), (1, five 165)],
    .pick (.node 77) zero (five 83) (five 99),
    .pick (.node 75) (five 170) (five 99) (five 180),
    .pick (.node 33) (five 180) (five 5) (five 196),
    .pick (.node 31) (five 196) (five 21) (five 212),
    .pick (.node 77) zero (five 88) (five 104),
    .pick (.node 75) (five 110) (five 104) (five 185),
    .pick (.node 33) (five 185) (five 10) (five 201),
    .pick (.node 31) (five 201) one (five 217)]

private theorem addOuts : gejAddGeVar.extract.outs = nodes (List.range' 207 16) := by
  decide +kernel

private theorem addSteps : Extract.programmed gejAddGeVar.extract (gejBounds ++ geBounds) 222
    addLinks [(gejAddGeVar.extract.outs, gejBounds)] []
    [⟨25, gejBounds, gejBounds⟩] = true := by decide +kernel

/-- The function adds an affine point to a point. -/
theorem gejAddGeVar_adds {F : Calls} (calls : GroupCalls F) :
    Adds (gejAddGeVar.extract.eval F) := by
  intro a b P Q ⟨fitA, pointA⟩ ⟨fitB, pointB⟩
  have fit : Within (a ++ b) (gejBounds ++ geBounds) := Within.append fitA fitB
  have sizeA : a.length = 16 := fitA.length_eq
  have sizeB : b.length = 11 := fitB.length_eq
  have size : (a ++ b).length = 27 := by rw [List.length_append, sizeA, sizeB]
  obtain ⟨w, trace, steps, bound, -⟩ := Extract.program addSteps calls.toFieldCalls fit
    (by simpa only [List.forall_mem_singleton] using calls.doubleBounds)
  have result := trace.result
  rw [Extract.result, addOuts] at result
  have bound := bound _ (.head _)
  rw [addOuts] at bound
  rw [show row (gejAddGeVar.extract.eval F) 16 (a ++ b) = _ from result]
  refine ⟨bound, ?_⟩
  -- the arguments
  have lastA : w 15 = a.getD 15 0 := by
    rw [trace.arg 15 (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  have lastB : w 26 = b.getD 10 0 := by
    rw [trace.arg 26 (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), sizeA]
  have ax (k : Nat) (le : k + 5 ≤ 16) : coordinate a k = field w (five k) := by
    rw [← coordinate_left (b := b) (by omega), coordinate_argument trace (by omega)]
  have bx (k : Nat) (le : k + 5 ≤ 11) : coordinate b k = field w (five (16 + k)) := by
    rw [← coordinate_right (a := a) sizeA, coordinate_argument trace (by omega)]
  have smallA : w 15 ≤ 0xffffffff#64 := lastA ▸ of_getD fitA (k := 15) rfl
  have smallB : w 26 ≤ 0xffffffff#64 := lastB ▸ of_getD fitB (k := 10) rfl
  have flag : w 222 = if w 15 = 0 then
      (if w 26 = 0 then (if w 74 = 0 then 0 else (if w 76 = 0 then 1 else w 93)) else w 15)
      else w 26 := by
    tape_cone trace [15, 26, 74, 76, 93] [222]
    bv_decide
  have c31 : w 31 = if w 15 = 0 then 1 else 0 := by
    tape_cone trace [15] [31]
    bv_decide
  have c33 : w 33 = if w 26 = 0 then 1 else 0 := by
    tape_cone trace [26] [33]
    bv_decide
  have c75 : w 75 = if w 74 = 0 then 1 else 0 := by
    tape_cone trace [74] [75]
    bv_decide
  have c77 : w 77 = if w 76 = 0 then 1 else 0 := by
    tape_cone trace [76] [77]
    bv_decide
  have argA : (nodes (List.range 16)).map (·.of w) = a := by
    rw [arguments_words trace (by omega), List.take_left' sizeA]
  have xa : coordinate a 0 = field w (five 0) := ax 0 (by decide)
  have ya : coordinate a 5 = field w (five 5) := ax 5 (by decide)
  have za : coordinate a 10 = field w (five 10) := ax 10 (by decide)
  have xb : coordinate b 0 = field w (five 16) := bx 0 (by decide)
  have yb : coordinate b 5 = field w (five 21) := bx 5 (by decide)
  have doubled := (calls.double a P ⟨fitA, pointA⟩).2
  rw [← lastA, xa, ya, za] at pointA
  rw [← lastB, xb, yb] at pointB
  change if w 222 = 0 then Jacobian (field w (five 207)) (field w (five 212))
    (field w (five 217)) (P + Q) else P + Q = 0
  simp only [addLinks, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, Link.Holds] at steps
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32⟩ := steps
  have zeroField : field w zero = 0 := by
    simp [field, zero, nodes, Operand.of, element, limbs]
  have oneField : field w one = 1 := by
    simp [field, one, Operand.of, element, limbs]
  simp only [Operand.of, c31, c33, c75, c77, zeroField, oneField]
    at s6 s8 s20 s21 s22 s23 s25 s26 s27 s28 s29 s30 s31 s32
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat] at s5 s7 s11 s15 s18 s24
  -- the double of the first point
  have same : (nodes (List.range' 78 16)).map (·.of w) = Secp.row (F 25) 16 a := by
    rw [s19, argA, Secp.row, List.range_eq_range']
    rfl
  rw [← same] at doubled
  have dbl : if w 93 = 0 then
      Jacobian (field w (five 78)) (field w (five 83)) (field w (five 88)) (P + P)
      else P + P = 0 := doubled
  rw [flag]
  by_cases infA : w 15 = 0
  swap
  · -- the first point is at infinity
    rw [ite_eq_right infA] at pointA ⊢
    simp only [infA, ite_false, ite_true] at s23 s28 s32
    subst pointA
    rw [zero_add, s23, s28, s32]
    by_cases infB : w 26 = 0
    · rw [ite_eq_left infB] at pointB ⊢
      obtain ⟨h, eq⟩ := pointB
      exact ⟨_, _, h, eq, by ring, by ring, one_ne_zero⟩
    · rwa [ite_eq_right infB] at pointB ⊢
  rw [ite_eq_left infA] at pointA ⊢
  simp only [infA, ite_true, ite_false, BitVec.reduceEq] at s23 s28 s32
  by_cases infB : w 26 = 0
  swap
  · -- the second point is at infinity
    rw [ite_eq_right infB] at pointB ⊢
    simp only [infB, ite_false, ite_true] at s22 s27 s31
    subst pointB
    rw [ite_eq_left infA, add_zero, s23, s22, s28, s27, s32, s31]
    exact pointA
  rw [ite_eq_left infB] at pointB ⊢
  simp only [infB, ite_true, ite_false, BitVec.reduceEq] at s22 s27 s31
  obtain ⟨hQ, eqQ⟩ := pointB
  have point' : Jacobian (field w (five 16)) (field w (five 21)) 1 Q :=
    ⟨_, _, hQ, eqQ, by ring, by ring, one_ne_zero⟩
  rw [s23, s22, s28, s27, s32, s31]
  have u : field w (nodes [63, 65, 66, 67, 68]) =
      field w (five 16) * field w (five 10) ^ 2 - field w (five 0) * 1 ^ 2 := by
    rw [s5, s2, s1]
    ring
  have v : -field w (five 69) =
      field w (five 21) * field w (five 10) ^ 3 - field w (five 5) * 1 ^ 3 := by
    rw [s7, s4, s3, s1]
    ring
  by_cases hu : field w (nodes [63, 65, 66, 67, 68]) = 0
  · -- equal first coordinates
    have h74 : w 74 = 1 := by rw [s6, ite_eq_left hu]
    simp only [h74, BitVec.reduceEq, ite_false, ite_true] at s21 s26 s30 ⊢
    have cases := pointA.same point' (by
      have := u
      rw [hu] at this
      linear_combination -this)
    by_cases hv : field w (five 69) = 0
    · have h76 : w 76 = 1 := by rw [s8, ite_eq_left hv]
      simp only [h76, BitVec.reduceEq, ite_false, ite_true] at s20 s25 s29 ⊢
      have eq : P = Q := cases.1 (by
        have := v
        rw [hv, neg_zero] at this
        linear_combination -this)
      rw [s21, s20, s26, s25, s30, s29, ← eq]
      exact dbl
    · have h76 : w 76 = 0 := by rw [s8, ite_eq_right hv]
      simp only [h76, ite_true, BitVec.reduceEq, ite_false]
      refine cases.2 fun eq => hv ?_
      have := v
      rw [eq, one_pow, mul_one, sub_self, neg_eq_zero] at this
      exact this
  · -- the general case
    have h74 : w 74 = 0 := by rw [s6, ite_eq_right hu]
    simp only [h74, ite_true, BitVec.reduceEq, ite_false] at s21 s26 s30 ⊢
    rw [s21, s26, s30]
    refine pointA.add point' u v hu ?_ ?_ (by rw [s9]; ring)
    · rw [s18, s14, s13, s12, s11, s10]
      ring
    · rw [s24, s16, s17, s15, s18, s14, s13, s12, s11, s10]
      ring

end BtcLean.Impl.ISA.RV64.CoreSecp
