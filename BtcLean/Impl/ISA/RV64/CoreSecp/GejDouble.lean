import BtcLean.Impl.ISA.RV64.CoreSecp.FieldMultiply
import BtcLean.Impl.ISA.Secp.Half
import BtcLean.Impl.ISA.Tape.Cone
import Std.Tactic.BVDecide

/-!
  # Doubling a point in Core on RV64

  Checked claims:
  * The linked function gives the double of a point.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp

/-- The function `secp256k1_gej_double`. -/
def gejDouble : Function where
  entry := 0x6ab150
  number := 25
  objects := [{ reg := 11, words := 15, tail := 4, full := true, read := true, written := false },
    { reg := 10, words := 15, tail := 4, full := true, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 46
  result := none
  kept := saved
  code := gejDoubleCode
  pools := [⟨0, 0x9b9b50, [.const 0xffffefffffc2f]⟩,
    ⟨0, 0x9b9c20, [.const 0x3ffffbfffff0bc]⟩,
    ⟨0, 0x9b9c28, [.const 0x5ffff9ffffe91a]⟩,
    ⟨0, 0xd04a98, [.addr 35 0]⟩,
    ⟨35, 0, [.addr 36 0]⟩]
  callees := [feMulInner.toCallee, feMulInnerSame.toCallee, feSqrInner.toCallee,
    feSqrInnerSame.toCallee]
  joins := []

read_function gejDouble 4000

/-- The same function, with the result in the place of the argument. -/
def gejDoubleSame : Function := { gejDouble with
  objects := [{ reg := 11, words := 15, tail := 4, full := true, read := true, written := true }]
  same := [(10, 11)] }

read_function gejDoubleSame 4000

theorem gejDoubleSame_extract : gejDoubleSame.extract = gejDouble.extract :=
  Extract.eq_of (by decide +kernel)

private def links : List Link :=
  [.mul (five 10) (five 5) (five 19),
    .sqr (five 5) (five 24),
    .sqr (five 0) (five 29),
    .line (nodes [66, 70, 69, 72, 74]) [(-1, five 24)],
    .mul (nodes [66, 70, 69, 72, 74]) (five 0) (five 76),
    .line (nodes [47, 48, 49, 42, 43]) [(3, five 29)],
    .sqr (nodes [67, 68, 62, 73, 75]) (five 81),
    .sqr (five 24) (five 96),
    .line (five 101) [(3, five 76), (1, five 81)],
    .mul (five 101) (nodes [67, 68, 62, 73, 75]) (five 106),
    .line (nodes [91, 92, 94, 95, 93]) [(2, five 76), (1, five 81)],
    .line (nodes [118, 119, 120, 116, 117]) [(-1, five 96), (-1, five 106)]]

private theorem outs : gejDouble.extract.outs = nodes [91, 92, 94, 95, 93, 118, 119, 120, 116, 117,
    19, 20, 21, 22, 23, 18] := by decide +kernel

private theorem steps : Extract.programmed gejDouble.extract gejBounds 120 links
    [(gejDouble.extract.outs, gejBounds), (nodes [47, 48, 49, 42, 43], magnitude 32),
      (nodes [67, 68, 62, 73, 75], magnitude 8)] [] = true := by decide +kernel

set_option exponentiation.threshold 512 in
/-- Half of an element. -/
private theorem half {F : Calls} {args : List Word} {w : Nat → Word}
    (trace : Trace F gejDouble.extract 120 args w)
    (t : Within ((nodes [47, 48, 49, 42, 43]).map (·.of w)) (magnitude 32))
    (l : Within ((nodes [67, 68, 62, 73, 75]).map (·.of w)) (magnitude 8)) :
    2 * field w (nodes [67, 68, 62, 73, 75]) = field w (nodes [47, 48, 49, 42, 43]) := by
  refine field_half t l (by decide) ?_
  have t := Within.five t (by decide)
  have l := Within.five l (by decide)
  simp only [nodes, List.map_cons, List.map_nil, Operand.of]
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul, Operand.of] at t l
  tape_cone trace [29, 48, 49, 42, 43] [47, 67, 68, 62, 73, 75]
  simp only [wide, BtcLean.Secp256k1.fieldPrime]
  bv_decide

/-- The result has the bounds of a point. -/
theorem gejDouble_bounded {F : Calls} (calls : FieldCalls F) {a : List Word}
    (fit : Within a gejBounds) : Within (row (gejDouble.extract.eval F) 16 a) gejBounds := by
  obtain ⟨w, trace, -, bound, -⟩ := Extract.program steps calls fit
  have result := trace.result
  rw [Extract.result, outs] at result
  have bound := bound _ (.head _)
  rw [outs] at bound
  rwa [show row (gejDouble.extract.eval F) 16 a = _ from result]

/-- The third coordinate of the result is the product of `y` and `z`. -/
theorem gejDouble_z {F : Calls} (calls : FieldCalls F) {a : List Word}
    (fit : Within a gejBounds) :
    coordinate (row (gejDouble.extract.eval F) 16 a) 10 = coordinate a 5 * coordinate a 10 := by
  obtain ⟨w, trace, steps, -, -⟩ := Extract.program steps calls fit
  have size : a.length = 16 := fit.length_eq
  have result := trace.result
  rw [Extract.result, outs] at result
  rw [show row (gejDouble.extract.eval F) 16 a = _ from result,
    coordinate_argument trace (k := 5) (by omega), coordinate_argument trace (k := 10) (by omega)]
  change field w (five 19) = field w (five 5) * field w (five 10)
  have := steps _ (.head _)
  rw [Link.Holds] at this
  rw [this, mul_comm]

/-- The function doubles a point. -/
theorem gejDouble_doubles {F : Calls} (calls : FieldCalls F) :
    Doubles (gejDouble.extract.eval F) := by
  intro a P ⟨fit, point⟩
  obtain ⟨w, trace, steps, bound, -⟩ := Extract.program steps calls fit
  have size : a.length = 16 := fit.length_eq
  have result := trace.result
  rw [Extract.result, outs] at result
  have within := And.intro (bound _ (.tail _ (.tail _ (.head _)))) (bound _ (.tail _ (.head _)))
  have bound := bound _ (.head _)
  rw [outs] at bound
  rw [show row (gejDouble.extract.eval F) 16 a = _ from result]
  refine ⟨bound, ?_⟩
  simp only [links, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    Link.Holds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at steps
  have half := half trace within.2 within.1
  have flag : w 18 = w 15 := by
    have small : w 15 ≤ 0xffffffff#64 := by
      have := of_getD fit (k := 15) rfl
      rwa [← trace.arg 15 (by omega)] at this
    tape_cone trace [15] [18]
    bv_decide
  rw [← trace.arg 15 (by omega), coordinate_argument trace (by omega),
    coordinate_argument trace (by omega), coordinate_argument trace (by omega)] at point
  change if w 18 = 0 then Jacobian (field w (nodes [91, 92, 94, 95, 93]))
    (field w (nodes [118, 119, 120, 116, 117])) (field w (five 19)) (P + P) else P + P = 0
  rw [flag]
  by_cases zero : w 15 = 0
  · rw [ite_eq_left zero] at point ⊢
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ := steps
    simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] at s4 s6 s9 s11 s12
    refine point.double (l := field w (nodes [67, 68, 62, 73, 75])) ?_ ?_ ?_ (by rw [s1]; ring)
    · rw [half, s6, s3]
      ring
    · rw [s11, s7, s5, s4, s2]
      ring
    · rw [s12, s10, s9, s8, s11, s7, s5, s4, s2]
      ring
  · rw [ite_eq_right zero] at point ⊢
    rw [point, add_zero]

end BtcLean.Impl.ISA.RV64.CoreSecp
