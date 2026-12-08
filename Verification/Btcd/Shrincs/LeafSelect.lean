import Shrincs.Code

/-!
  # Selecting the stateful leaf: `leafSelect`

  `Structure.leafSelect(ctr)` asks `MaxStateCounter` for the last counter
  that selects a stateful leaf, returns `(0, 0, false)` when there is none
  or `ctr` is past it, and otherwise returns `(ctr, 255 - depth, true)` for a
  balanced tree, `(0, 255 - depth, true)` for the bottom-left leaf of an
  unbalanced tree (`ctr == depth`), and `(1, 254 - ctr, true)` for its
  right-hand leaves. This module proves that the result is the spec's
  `shrincsSfLeafSelect` of the two structure bytes and `some ctr`.

  The triple requires the shape byte to be 0 or 1, the precondition the Go
  doc comment states ("The structure must be valid") and that `GenerateKey`,
  `ParsePrivateKey` and `Sign` establish with `validate`. Go's `balanced()`
  treats every shape other than 1 as unbalanced, while the spec selects no
  leaf for an unknown shape, so the two differ on shapes above 1, which no
  caller passes. The counter is a `uint64`, so the spec's counter is below
  `2 ^ 64`. The balanced depth is not bounded here, matching the spec, which
  does not bound it either. Go's `uint8` subtractions `255 - depth` and
  `254 - uint8(ctr)` do not wrap: the second runs only for an unbalanced
  tree with `ctr < depth ≤ 255`.

  Checked claims:
  - `wpBalanced`, `wpBalancedPtr`: `balanced()` is `Shape == 1`.
  - `wpMaxStateCounter`, `wpMaxStateCounterPtr`: `MaxStateCounter()` returns
    `maxStateCounterGo`.
  - `leafSelect_go`: the spec's `shrincsSfLeafSelect`, for a shape of 0 or
    1 and a counter below `2 ^ 64`, unfolded into the order Go tests it.
  - `shrincsSfLeafSelect_lt`: a selected leaf's index is below `2 ^ 64` and
    its height below `2 ^ 8`, so Go's `uint64` and `uint8` results hold the
    spec's values exactly.
  - `wpLeafSelect`: `s.leafSelect(ctr)` returns the spec's selection.
  - `shift_sub_one`, `W64_toNat`, `W8_sub`, `W8_sub_u64`, `eq_W64_u8`: the
    word arithmetic the proof uses.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- Go's `uint64` expression `1 << d - 1`, for a byte `d` below 64, is
`2 ^ d - 1`. -/
theorem shift_sub_one (d : w8) (h : d.toNat < 64) :
    (W64 1 <<< W64 (uint.Z d) - W64 1 : w64) = W64 ((2 ^ d.toNat - 1 : Nat) : Int) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 1 ≤ 2 ^ d.toNat := Nat.one_le_two_pow
  have hp2 : 2 ^ d.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) h
  simp only [W64, uint.Z, BitVec.toNat_ofInt, BitVec.shiftLeft_eq',
    BitVec.toNat_sub, BitVec.toNat_shiftLeft]
  push_cast
  simp only [Nat.shiftLeft_eq]
  have e1 : ((d.toNat : Int) % 18446744073709551616).toNat = d.toNat := by omega
  rw [e1]
  generalize 2 ^ d.toNat = p at *
  omega

/-- Converting a `uint64`'s value back to a `uint64` gives the word. -/
theorem W64_toNat (x : w64) : W64 (x.toNat : Int) = x := by
  apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_ofInt]; omega

/-- The `uint8` difference `a - d`, for a constant `a` below 256 and a byte
`d` at most `a`, is the natural-number difference. -/
theorem W8_sub (a : Nat) (d : w8) (ha : a < 256) (hd : d.toNat ≤ a) :
    W8 ((a - d.toNat : Nat) : Int) = W8 (a : Int) - d := by
  apply BitVec.eq_of_toNat_eq
  simp only [W8, BitVec.toNat_ofInt, BitVec.toNat_sub]
  have := d.isLt
  omega

/-- The `uint8` difference `a - uint8(c)`, for a constant `a` below 256 and a
`uint64` `c` at most `a`, is the natural-number difference. -/
theorem W8_sub_u64 (a : Nat) (c : w64) (ha : a < 256) (hc : c.toNat ≤ a) :
    W8 ((a - c.toNat : Nat) : Int) = W8 (a : Int) - W8 (uint.Z c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [W8, uint.Z, BitVec.toNat_ofInt, BitVec.toNat_sub]
  omega

/-- A `uint64` equals the widened byte `d` exactly when their values are
equal. -/
theorem eq_W64_u8 (c : w64) (d : w8) : c = W64 (uint.Z d) ↔ c.toNat = d.toNat := by
  constructor
  · intro h; subst h; simp only [W64, uint.Z, BitVec.toNat_ofInt]; have := d.isLt; omega
  · intro h; apply BitVec.eq_of_toNat_eq
    simp only [W64, uint.Z, BitVec.toNat_ofInt]; have := d.isLt; omega

section
variable [GooseExts]

/-- What Go's `MaxStateCounter` returns for a structure, as a natural number
and a flag: no counter at depth 0, the depth for an unbalanced tree, and
`2 ^ 64 - 1` or `2 ^ depth - 1` for a balanced one. -/
def maxStateCounterGo (s : Structure) : Nat × Bool :=
  if s.Depth' = W8 0 then (0, false)
  else if s.Shape' ≠ W8 1 then (s.Depth'.toNat, true)
  else if 64 ≤ s.Depth'.toNat then (2 ^ 64 - 1, true)
  else (2 ^ s.Depth'.toNat - 1, true)

/-- For a shape byte of 0 or 1 and any counter `c`, the spec's
`shrincsSfLeafSelect` selects no leaf when `MaxStateCounter` reports none or
`c` is past it; otherwise it selects `(c, 255 - depth)` for a balanced tree,
`(0, 255 - depth)` when `c` is the depth, and `(1, 254 - c)` otherwise. -/
theorem leafSelect_go (sh dp : w8) (c : Nat) (hc : c < 2 ^ 64) (hsh : sh = W8 0 ∨ sh = W8 1) :
    BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [sh, dp]) (some c) =
      if (maxStateCounterGo ⟨sh, dp⟩).2 = false ∨ (maxStateCounterGo ⟨sh, dp⟩).1 < c then none
      else if sh = W8 1 then some (c, 255 - dp.toNat)
      else if c = dp.toNat then some (0, 255 - dp.toNat)
      else some (1, 254 - c) := by
  have hdp := dp.isLt
  by_cases h0 : dp = W8 0
  · subst h0
    rcases hsh with rfl | rfl <;> simp [BtcLean.Shrincs.shrincsSfLeafSelect, maxStateCounterGo]
  have h0' : dp.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  have h0b : ¬ dp = 0#8 := h0
  have hp : 1 ≤ 2 ^ dp.toNat := Nat.one_le_two_pow
  rcases hsh with rfl | rfl
  · simp only [BtcLean.Shrincs.shrincsSfLeafSelect, maxStateCounterGo, toU8, List.map,
      UInt8.toNat_ofBitVec, h0, h0', ↓reduceIte, BtcLean.Shrincs.fxmssShapeUnbalanced,
      BtcLean.Shrincs.fxmssHeight]
    split_ifs <;> simp_all <;> omega
  · simp only [BtcLean.Shrincs.shrincsSfLeafSelect, maxStateCounterGo, toU8, List.map,
      UInt8.toNat_ofBitVec, h0, h0', ↓reduceIte, BtcLean.Shrincs.fxmssShapeUnbalanced,
      BtcLean.Shrincs.fxmssShapeBalanced, BtcLean.Shrincs.fxmssHeight,
      BtcLean.Shrincs.fxmssIndexBits]
    split_ifs <;> simp_all <;> omega

/-- For a shape byte of 0 or 1 and a counter below `2 ^ 64`, a leaf the spec
selects has an index below `2 ^ 64` and a height below `2 ^ 8`. -/
theorem shrincsSfLeafSelect_lt (sh dp : w8) (c : Nat) (hc : c < 2 ^ 64)
    (hsh : sh = W8 0 ∨ sh = W8 1) {p : Nat × Nat}
    (h : BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [sh, dp]) (some c) = some p) :
    p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 8 := by
  rw [leafSelect_go sh dp c hc hsh] at h
  split_ifs at h <;> cases h <;> omega

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`balanced` tests for shape 1.** `s.balanced()` returns whether the
shape is 1. -/
theorem wpBalanced (K : ShrincsCode) (s : Structure) :
    {{ (True : IProp GF) }}
      (App (Val (s @!! Structure.ty @!! go!"balanced")) (Val #()))
    {{ RET #(decide (s.Shape' = W8 1)); True }} := by
  have := K.structure_type; have := K.shape_type
  wp_start
  wp_auto
  iapply HΦ; itrivial

/-- `balanced` called through a pointer to a structure `s` returns whether its
shape is 1, and gives the points-to back. -/
theorem wpBalancedPtr (K : ShrincsCode) (sp : Loc) (s : Structure) (dq : DFrac) :
    {{ (sp ↦{dq} s : IProp GF) }}
      (App (Val (sp @!! go.GoType.PointerType Structure.ty @!! go!"balanced")) (Val #()))
    {{ RET #(decide (s.Shape' = W8 1)); sp ↦{dq} s }} := by
  have := K.structure_type; have := K.shape_type
  wp_start as Hs
  wp_auto
  wp_apply wpBalanced K s
  iapply HΦ; iframe

/-- **`MaxStateCounter` is `maxStateCounterGo`.** `s.MaxStateCounter()`
returns the counter and flag `maxStateCounterGo s`. -/
theorem wpMaxStateCounter (K : ShrincsCode) (s : Structure) :
    {{ (True : IProp GF) }}
      (App (Val (s @!! Structure.ty @!! go!"MaxStateCounter")) (Val #()))
    {{ RET (PairV #(W64 ((maxStateCounterGo s).1 : Int)) #(maxStateCounterGo s).2); True }} := by
  have := K.structure_type; have := K.shape_type
  wp_start
  wp_auto
  by_cases hd : s.Depth' = W8 0
  · simp only [hd, decide_true]
    wp_auto
    simp only [maxStateCounterGo, hd, ↓reduceIte]
    iapply HΦ; itrivial
  simp only [hd, decide_false]
  wp_auto
  wp_apply wpBalancedPtr K s_ptr s _ $$ [s] as s
  · iframe
  by_cases hb : s.Shape' = W8 1
  · simp only [hb, decide_true]
    wp_auto
    by_cases h64 : 64 ≤ s.Depth'.toNat
    · have hz : uint.Z (W8 64) ≤ uint.Z s.Depth' := by simp only [uint.Z, show (W8 64 : w8).toNat = 64 from rfl]; omega
      simp only [hz, _root_.decide_true]
      wp_auto
      simp only [maxStateCounterGo, hd, hb, h64, ↓reduceIte, ne_eq, not_true_eq_false]
      iapply HΦ; itrivial
    · have hz : ¬ uint.Z (W8 64) ≤ uint.Z s.Depth' := by simp only [uint.Z, show (W8 64 : w8).toNat = 64 from rfl]; omega
      simp only [hz, decide_false]
      wp_auto
      rw [shift_sub_one _ (by omega)]
      simp only [maxStateCounterGo, hd, hb, h64, ↓reduceIte, ne_eq, not_true_eq_false]
      iapply HΦ; itrivial
  · simp only [hb, decide_false]
    wp_auto
    simp only [maxStateCounterGo, hd, hb, ↓reduceIte, ne_eq, not_false_eq_true]
    iapply HΦ; itrivial

/-- `MaxStateCounter` called through a pointer to a structure `s` returns
`maxStateCounterGo s` and gives the points-to back. -/
theorem wpMaxStateCounterPtr (K : ShrincsCode) (sp : Loc) (s : Structure) (dq : DFrac) :
    {{ (sp ↦{dq} s : IProp GF) }}
      (App (Val (sp @!! go.GoType.PointerType Structure.ty @!! go!"MaxStateCounter")) (Val #()))
    {{ RET (PairV #(W64 ((maxStateCounterGo s).1 : Int)) #(maxStateCounterGo s).2);
        sp ↦{dq} s }} := by
  have := K.structure_type; have := K.shape_type
  wp_start as Hs
  wp_auto
  wp_apply wpMaxStateCounter K s
  iapply HΦ; iframe

/-- **`leafSelect` is the spec's `shrincsSfLeafSelect`.** For a structure
whose shape is 0 or 1 and any `uint64` counter `ctr`, `s.leafSelect(ctr)`
returns `(index, height, true)` when the spec's `shrincsSfLeafSelect` of the
structure bytes and `some ctr` is `some (index, height)`, and `(0, 0, false)`
when it is `none`. -/
theorem wpLeafSelect (K : ShrincsCode) (s : Structure) (ctr : w64)
    (hshape : s.Shape' = W8 0 ∨ s.Shape' = W8 1) :
    {{ (True : IProp GF) }}
      (App (Val (s @!! Structure.ty @!! go!"leafSelect")) (Val #ctr))
    {{ RET (PairV (PairV #(W64 ((BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [s.Shape', s.Depth'])
            (some ctr.toNat)).getD (0, 0)).1) #(W8 ((BtcLean.Shrincs.shrincsSfLeafSelect
            (toU8 [s.Shape', s.Depth']) (some ctr.toNat)).getD (0, 0)).2))
          #((BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [s.Shape', s.Depth'])
            (some ctr.toNat)).isSome)); True }} := by
  have := K.structure_type; have := K.shape_type
  rw [leafSelect_go _ _ _ ctr.isLt hshape]
  have hm1 : (maxStateCounterGo s).1 < 2 ^ 64 := by
    have := s.Depth'.isLt
    have : 2 ^ s.Depth'.toNat - 1 < 2 ^ 64 ∨ 64 ≤ s.Depth'.toNat := by
      by_cases h : 64 ≤ s.Depth'.toNat
      · exact .inr h
      · left
        have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (by omega : s.Depth'.toNat < 64)
        omega
    unfold maxStateCounterGo; split_ifs <;> simp <;> omega
  have hlast : uint.Z (W64 ((maxStateCounterGo s).1 : Int)) = (maxStateCounterGo s).1 := by
    simp only [uint.Z, W64, BitVec.toNat_ofInt]; omega
  wp_start
  wp_auto
  wp_apply wpMaxStateCounterPtr K s_ptr s _ $$ [s] as s
  · iframe
  cases hok : (maxStateCounterGo s).2
  · simp only [Bool.not_false]
    wp_auto
    simp only [show (⟨s.Shape', s.Depth'⟩ : Structure) = s from rfl, _root_.true_or, ↓reduceIte,
      Option.getD_none, Option.isSome_none, Nat.cast_zero]
    iapply HΦ; itrivial
  simp only [Bool.not_true]
  wp_auto
  rw [hlast]
  by_cases hgt : (maxStateCounterGo s).1 < ctr.toNat
  · have hz : ((maxStateCounterGo s).1 : Int) < uint.Z ctr := by simp only [uint.Z]; omega
    simp only [hz, _root_.decide_true]
    wp_auto
    simp only [show (⟨s.Shape', s.Depth'⟩ : Structure) = s from rfl, hgt, _root_.or_true, ↓reduceIte,
      Option.getD_none, Option.isSome_none, Nat.cast_zero]
    iapply HΦ; itrivial
  have hz : ¬ ((maxStateCounterGo s).1 : Int) < uint.Z ctr := by simp only [uint.Z]; omega
  simp only [hz, decide_false]
  wp_auto
  simp only [show (⟨s.Shape', s.Depth'⟩ : Structure) = s from rfl, hgt, _root_.or_false,
    Bool.true_eq_false, ↓reduceIte]
  wp_apply wpBalancedPtr K s_ptr s _ $$ [s] as s
  · iframe
  by_cases hb : s.Shape' = W8 1
  · simp only [hb, _root_.decide_true, ↓reduceIte, Option.getD_some, Option.isSome_some]
    wp_auto
    rw [W64_toNat, W8_sub 255 _ (by norm_num) (by have := s.Depth'.isLt; omega)]
    iapply HΦ; itrivial
  simp only [hb, decide_false, ↓reduceIte]
  wp_auto
  by_cases he : ctr.toNat = s.Depth'.toNat
  · simp only [he, ↓reduceIte, Option.getD_some, Option.isSome_some]
    simp only [(eq_W64_u8 _ _).mpr he, _root_.decide_true]
    wp_auto
    rw [W8_sub 255 _ (by norm_num) (by have := s.Depth'.isLt; omega)]
    iapply HΦ; itrivial
  · have hne : ¬ ctr = W64 (uint.Z s.Depth') := fun h => he ((eq_W64_u8 _ _).mp h)
    simp only [hne, he, decide_false, ↓reduceIte, Option.getD_some, Option.isSome_some]
    wp_auto
    have hle : ctr.toNat ≤ 254 := by
      have := s.Depth'.isLt
      have : (maxStateCounterGo s).1 = s.Depth'.toNat := by
        simp only [maxStateCounterGo]; split_ifs <;> simp_all
      omega
    rw [W8_sub_u64 254 _ (by norm_num) hle]
    iapply HΦ; itrivial

end
end ShrincsGo
end Perennial
