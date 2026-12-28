import BtcLean.Impl.ISA.Secp.Multiply
import BtcLean.Impl.ISA.Tape.Extend
import BtcLean.Impl.ISA.Tape.Reduces

/-!
  # Checks for the functions that reduce a scalar

  Checked claims:
  * The check of the sums, and an equation between bit vectors, give the statement about the
    function.
-/

namespace BtcLean.Impl.ISA.Secp

set_option exponentiation.threshold 520

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape
open BtcLean.Secp256k1 (groupOrder)

/-- The bounds of `n` whole words. -/
def whole (n : Nat) : List Nat := List.replicate n (2 ^ 64 - 1)

/-- The number in the argument words from number `k` on. -/
theorem eval_scalar {args xs : List Word} {k n : Nat} (h : xs.length = n)
    (small : k + n < Terms.width) (at_ : ∀ (i : Nat) (x : Word), xs[i]? = some x →
      args[k + i]? = some x) :
    (line 64 1 k n).eval (args.map fun x => (x.toNat : Int)) = scalar xs := by
  subst h
  have := eval_line (b := 64) (c := 1) small at_
  rwa [one_mul] at this

theorem getElem?_zero_add {args : List Word} (i : Nat) (x : Word) (h : args[i]? = some x) :
    args[0 + i]? = some x := by
  rwa [Nat.zero_add]

/-- Two numbers below a modulus that are congruent are equal. -/
theorem eq_of_dvd {a b M : Nat} (h : (M : Int) ∣ a - b) (ha : a < M) (hb : b < M) : a = b :=
  (Nat.modEq_iff_dvd.mpr h).symm.eq_of_lt_of_lt ha hb

variable {F : Calls} {e : Extract} {last : Nat} {near : List Operand} {x : Operand}

/-- The comparison with the order of the group. -/
def Compares (F : Calls) (e : Extract) (last : Nat) (vs : List Nat) (near : List Operand)
    (x : Operand) (more : List Equation) (limit : List (Operand × Nat)) : Prop :=
  ∀ args w, Facts F e last args vs near more limit w →
    (wide 64 (near.map (·.of w))).ult (BitVec.ofNat 320 (2 * groupOrder)) = true →
    x.of w = bif (wide 64 (near.map (·.of w))).ult (BitVec.ofNat 320 groupOrder) then 0#64
      else 1#64

/-- The equation of a sum. -/
def sum : Terms := line 64 1 0 4 ++ line 64 1 4 4

/-- A checked function adds two scalars. -/
theorem AddsScalars.of_check {vs : List Nat}
    (h : e.reduces [] (whole 8) (whole 4) vs 64 groupOrder last near x
      [⟨weigh 64 1 near, sum, 2 ^ 512⟩] [] = true) (four : e.outs.length = 4)
    (top : Nat.blt (highest 64 vs) (2 ^ 512) = true)
    (compare : Compares F e last vs near x [⟨weigh 64 1 near, sum, 2 ^ 512⟩] []) :
    AddsScalars (e.eval F) := by
  intro a b ha hb
  have value : sum.eval ((a ++ b).map fun x => (x.toNat : Int)) = scalar a + scalar b := by
    rw [sum, eval_append, eval_scalar (xs := a) ha.1 (by decide) fun i x at_ => by
      rw [Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).choose]
      exact at_, eval_scalar (xs := b) hb.1 (by decide) fun i x at_ => by
      rw [List.getElem?_append_right (by rw [ha.1]; omega), ha.1, Nat.add_sub_cancel_left]
      exact at_]
  have sum_eq {w} (facts : Facts F e last (a ++ b) vs near [⟨weigh 64 1 near, sum, 2 ^ 512⟩] []
      w) : limbs 64 (near.map (·.of w)) = scalar a + scalar b := by
    have := facts.more _ (.head _)
    dsimp only at this
    rw [value, sumOf_weigh, one_mul] at this
    refine eq_of_dvd (by exact_mod_cast this)
      (Nat.lt_of_le_of_lt (limbs_le facts.within) (Nat.blt_eq.mp top))
      (Nat.lt_trans (Nat.add_lt_add ha.2 hb.2) (by decide))
  have fit : Within (a ++ b) (whole 8) :=
    Within.of_length (by rw [List.length_append, ha.1, hb.1])
  obtain ⟨w, facts, eq, -⟩ := Extract.remainder h (F := F) (by simp) fit
    (fun w facts => by
      have := ha.2
      have := hb.2
      rw [sum_eq facts]
      omega)
    (compare _)
  rw [Extract.result, four, sum_eq facts] at eq
  exact eq

/-- The number before the comparison is a sum of 256 bits and a small multiple. -/
def folds (near low : List Operand) (k : Operand) : Equation :=
  ⟨weigh 64 1 near ++ (weigh 64 (-1) low ++ [(-((2 ^ 256 - groupOrder : Nat) : Int), k)]), [],
    2 ^ 512⟩

/-- The facts about a reduction of 512 bits. -/
def wideFacts (near low : List Operand) (k : Operand) : List Equation :=
  [⟨weigh 64 1 near, line 64 1 0 8, groupOrder⟩, folds near low k]

/-- A checked function reduces a number with 512 bits. -/
theorem ReducesWide.of_check {vs : List Nat} {low : List Operand} {k : Operand}
    (h : e.reduces [] (whole 8) (whole 4) vs 64 groupOrder last near x (wideFacts near low k)
      [(k, 4)] = true) (four : e.outs.length = 4) (size : low.length = 4)
    (top : Nat.blt (highest 64 vs) (2 ^ 512) = true)
    (compare : Compares F e last vs near x (wideFacts near low k) [(k, 4)]) :
    ReducesWide (e.eval F) := by
  intro a ha
  obtain ⟨w, facts, eq, -⟩ := Extract.remainder h (F := F) (by simp) (Within.of_length ha)
    (fun w facts => by
      have := facts.more _ (.tail _ (.head _))
      rw [folds] at this
      dsimp only at this
      rw [sumOf_append, sumOf_append, sumOf_weigh, sumOf_weigh, one_mul, sumOf, sumOf,
        show Terms.eval _ [] = 0 from rfl] at this
      have small : (k.of w).toNat ≤ 4 := facts.limit (k, 4) (.head _)
      have lower : limbs 64 (low.map (·.of w)) < 2 ^ 256 :=
        scalar_lt (n := 4) (by rw [List.length_map, size])
      have order : 2 ^ 256 - groupOrder < 2 ^ 130 := by decide
      have product : (2 ^ 256 - groupOrder) * (k.of w).toNat ≤ 2 ^ 130 * 4 :=
        Nat.mul_le_mul order.le small
      rw [eq_of_dvd (a := limbs 64 (near.map (·.of w)))
        (b := limbs 64 (low.map (·.of w)) + (2 ^ 256 - groupOrder) * (k.of w).toNat)
        (M := 2 ^ 512) (by
          convert this using 1
          push_cast
          ring) (Nat.lt_of_le_of_lt (limbs_le facts.within) (Nat.blt_eq.mp top)) (by omega)]
      have : 2 ^ 256 + 2 ^ 130 * 4 < 2 * groupOrder := by decide
      omega)
    (compare _)
  have := facts.more _ (.head _)
  dsimp only at this
  rw [eval_scalar ha (by decide) getElem?_zero_add, sumOf_weigh, one_mul] at this
  rw [Extract.result, four] at eq
  exact eq.trans (Nat.modEq_iff_dvd.mpr this).symm

/-- The arguments are the first words. -/
theorem arguments {args : List Word} {w : Nat → Word} (h : Trace F e last args w) :
    args = (List.range args.length).map w := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map]
  rcases Nat.lt_or_ge i args.length with lt | ge
  · rw [List.getElem?_range lt, Option.map_some, h.arg i lt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem lt]
    rfl
  · rw [List.getElem?_eq_none ge, List.getElem?_eq_none (by simpa using ge)]
    rfl

/-- The number in 32 argument bytes. -/
theorem bigEndian_arguments {args : List Word} {w : Nat → Word} (h : Trace F e last args w)
    (four : args.length = 4) :
    bigEndian args = limbs 64 [swap (w 3), swap (w 2), swap (w 1), swap (w 0)] := by
  rw [arguments h, four]
  rfl

private theorem compare_order {v : List Word} (h : limbs 64 v < 2 ^ 256) :
    (wide 64 v).ult (BitVec.ofNat 320 groupOrder) = decide (limbs 64 v < groupOrder) := by
  rw [BitVec.ult, wide_value (Nat.lt_trans h (by decide)), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (show groupOrder < 2 ^ 256 by decide) (by decide))]

/-- A checked function reads a number from 32 bytes and reduces it. -/
theorem ReadsScalar.of_check
    (h : e.reduces [] (whole 4) (whole 4) (whole 4) 64 groupOrder last near x [] [] = true)
    (four : e.outs.length = 4)
    (bytes : ∀ args w, Trace F e last args w →
      near.map (·.of w) = [swap (w 3), swap (w 2), swap (w 1), swap (w 0)])
    (compare : Compares F e last (whole 4) near x [] []) : ReadsScalar (e.eval F) := by
  intro a ha
  obtain ⟨w, facts, eq, -⟩ := Extract.remainder h (F := F) (by simp) (Within.of_length ha)
    (fun w facts => Nat.lt_trans (scalar_lt (n := 4) facts.within.length_eq) (by decide))
    (compare _)
  rw [Extract.result, four, bytes a w facts.trace, ← bigEndian_arguments facts.trace ha] at eq
  exact eq

/-- A checked function reads a number from 32 bytes and reduces it. It also gives the result of the
comparison. -/
theorem ReadsScalarFlag.of_check {flag : Operand} (h : ReadsScalar ((e.first 4).eval F))
    (numbers : e.numbered 4 last = true) (out : e.outs[4]? = some flag)
    (compare : ∀ args w, Trace F e last args w →
      flag.of w = bif (wide 64 [swap (w 3), swap (w 2), swap (w 1), swap (w 0)]).ult
        (BitVec.ofNat 320 groupOrder) then 0#64 else 1#64) : ReadsScalarFlag (e.eval F) := by
  intro a ha
  refine ⟨(congrArg scalar (List.map_congr_left fun j mem => ?_)).trans (h a ha), ?_⟩
  · exact (Extract.eval_first (List.mem_range.mp mem)).symm
  · have trace := Extract.trace (F := F) (e := e) (args := a) (last := last) (by rwa [ha])
    rw [trace.out out, compare a _ trace, compare_order (scalar_lt (n := 4) rfl),
      ← bigEndian_arguments trace ha]
    by_cases lt : bigEndian a < groupOrder <;> simp [lt]

/-- A checked function negates a scalar. -/
theorem NegatesScalar.of_check (numbers : e.numbered 4 last = true) (four : e.outs.length = 4)
    (final : ∀ args w, Trace F e last args w →
      (wide 64 [w 0, w 1, w 2, w 3]).ult (BitVec.ofNat 320 groupOrder) = true →
      wide 64 (e.outs.map (·.of w)) = bif wide 64 [w 0, w 1, w 2, w 3] == 0 then 0
        else BitVec.ofNat 320 groupOrder - wide 64 [w 0, w 1, w 2, w 3]) :
    NegatesScalar (e.eval F) := by
  intro a ⟨ha, small⟩
  have trace := Extract.trace (F := F) (e := e) (args := a) (last := last) (by rwa [ha])
  generalize wordOf F a e.ops = w at trace
  have eq : a = [w 0, w 1, w 2, w 3] := by
    rw [arguments trace, ha]
    rfl
  rw [eq] at small ⊢
  have room : scalar [w 0, w 1, w 2, w 3] < 2 ^ 256 := scalar_lt (n := 4) rfl
  have value := wide_value (Nat.lt_trans room (by decide))
  have order : (BitVec.ofNat 320 groupOrder).toNat = groupOrder := by decide
  have := final a w trace (by rw [compare_order room, decide_eq_true small])
  have outs : row (e.eval F) 4 [w 0, w 1, w 2, w 3] = e.outs.map (·.of w) := by
    rw [← eq, ← trace.result, Extract.result, four, row]
  have small' : limbs 64 (e.outs.map (·.of w)) < 2 ^ 256 :=
    scalar_lt (n := 4) (by rw [List.length_map, four])
  rw [outs, scalar, ← wide_value (Nat.lt_trans small' (by decide)), this]
  by_cases zero : wide 64 [w 0, w 1, w 2, w 3] = 0
  · rw [zero] at value ⊢
    rw [scalar, ← value]
    decide
  · rw [beq_eq_false_iff_ne.mpr zero, Bool.cond_false, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, value, order]
      exact small.le), value, order]
    have : limbs 64 [w 0, w 1, w 2, w 3] ≠ 0 := fun eq =>
      zero (BitVec.eq_of_toNat_eq (value.trans eq))
    exact (Nat.mod_eq_of_lt (by omega)).symm

end BtcLean.Impl.ISA.Secp
