import Shrincs.TreeConstructors

/-!
  # Selecting a stateful leaf in a prescribed tree

  The Go tree remembers the last counter at construction. At depth zero
  even that counter selects no stateful leaf. For a selected leaf the Go
  result stores its depth, while the specification gives its height above
  the bottom of the FXMSS address space. The two add to 255.

  Checked claims:
  * `leafSelect_go` expresses the specification in the order Go tests the counter.
  * `shrincsSfLeafSelect_lt` bounds the resulting index and height.
  * `wpMaxStateCounter` reads the last counter unless the tree has depth zero.
  * `wpLeafAt` computes the selected position in a non-joined tree at the root.
  * `wpLeafSelect` and `wpLeafSelectPtr` return the specified position and
    success flag for every counter of a valid prescribed layout.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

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

/-- The last usable counter for the specification in the 64-bit counter domain.
It gives no counter at depth 0, the depth for an unbalanced tree, and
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
      BtcLean.Shrincs.fxmssShapeBalanced, BtcLean.Shrincs.fxmssHeight]
    split_ifs <;> simp_all <;> omega

/-- For a shape byte of 0 or 1 and a counter below `2 ^ 64`, a leaf the spec
selects has an index below `2 ^ 64` and a height below `2 ^ 8`. -/
theorem shrincsSfLeafSelect_lt (sh dp : w8) (c : Nat) (hc : c < 2 ^ 64)
    (hsh : sh = W8 0 ∨ sh = W8 1) {p : Nat × Nat}
    (h : BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [sh, dp]) (some c) = some p) :
    p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 8 := by
  rw [leafSelect_go sh dp c hc hsh] at h
  split_ifs at h <;> cases h <;> omega

/-- Go names a leaf by index and depth, while the specification uses index and height. -/
noncomputable def leafOfPosition (p : Nat × Nat) : Leaf :=
  ⟨W64 (p.1 : Int), W8 ((255 - p.2 : Nat) : Int)⟩

/-- The return pair contains the selected leaf and true, or the zero leaf and false. -/
noncomputable def leafResult [GoGlobalContext] (p : Option (Nat × Nat)) : val :=
  PairV #((p.map leafOfPosition).getD (zero_val Leaf)) #p.isSome

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `MaxStateCounter` returns the stored counter except at depth zero,
where it returns zero and false. -/
theorem wpMaxStateCounter (K : TreeCode) (t : Tree) :
    {{ (True : IProp GF) }}
      (App (Val (t @!! Tree.ty @!! go!"MaxStateCounter")) (Val #()))
    {{ RET (PairV #(if t.depth' = W8 0 then W64 0 else t.last')
          #(decide (t.depth' ≠ W8 0))); True }} := by
  have := K.tree_type; have := K.treeKind_type
  wp_start
  wp_auto
  by_cases hd : t.depth' = W8 0
  · simp only [hd, _root_.decide_true, ↓reduceIte, ne_eq, not_true_eq_false, decide_false]
    wp_auto
    iapply HΦ; itrivial
  · simp only [hd, decide_false, ↓reduceIte, ne_eq, not_false_eq_true, _root_.decide_true]
    wp_auto
    iapply HΦ; itrivial

/-- For a valid prescribed layout the pointer method returns the specification's
counter bound and flag, preserving the tree. -/
theorem wpMaxStateCounterPtr (K : TreeCode) (tp : Loc) (s : Structure) (dq : DFrac)
    (hv : validStructure s) :
    {{ (tp ↦{dq} prescribedTree s : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType Tree.ty @!! go!"MaxStateCounter")) (Val #()))
    {{ RET (PairV #(W64 ((maxStateCounterGo s).1 : Int)) #(maxStateCounterGo s).2);
        tp ↦{dq} prescribedTree s }} := by
  have := K.tree_type; have := K.treeKind_type
  wp_start as Ht
  wp_auto
  wp_apply wpMaxStateCounter K (prescribedTree s)
  by_cases hd : s.Depth' = W8 0
  · simp only [prescribedTree, maxStateCounterGo, hd, ↓reduceIte, ne_eq, not_true_eq_false,
      decide_false, Nat.cast_zero]
    iapply HΦ; iframe
  rcases hv with hu | ⟨hb, hmax⟩
  · simp only [prescribedTree, maxStateCounterGo, hd, hu, show (W8 0 : w8) ≠ W8 1 by decide,
      ne_eq, not_false_eq_true, ↓reduceIte, _root_.decide_true, uint.Z]
    iapply HΦ; iframe
  · simp only [prescribedTree, maxStateCounterGo, hd, hb, show ¬ 64 ≤ s.Depth'.toNat by omega,
      ne_eq, not_false_eq_true, not_true_eq_false, ↓reduceIte, _root_.decide_true]
    iapply HΦ; iframe

/-- At the root of a non-joined tree, `leafAt` uses the counter as the
balanced index or walks the unbalanced tree's right leaves before the final left leaf. -/
theorem wpLeafAt (K : TreeCode) (tp : Loc) (t : Tree) (dq : DFrac) (ctr : w64)
    (hk : t.kind' ≠ W8 2) :
    {{ (tp ↦{dq} t : IProp GF) }}
      (App (App (App (Val (tp @!! go.GoType.PointerType Tree.ty @!! go!"leafAt"))
        (Val #ctr)) (Val #(W64 0))) (Val #(W8 0)))
    {{ RET #(if t.kind' = W8 1 then (⟨ctr, t.depth'⟩ : Leaf)
        else if ctr.toNat = t.depth'.toNat then ⟨W64 0, t.depth'⟩
        else ⟨W64 1, W8 (uint.Z ctr) + W8 1⟩); tp ↦{dq} t }} := by
  have := K.tree_type; have := K.treeKind_type; have := K.leaf_type
  wp_start as Ht
  icases (tree_fields K _ _ _).1 $$ Ht with ⟨Hk, Hd, Hs, Hl, Ha, Hb, %Hn⟩
  wp_auto
  simp only [hk, decide_false]
  wp_auto
  have shift (x : w64) : W64 0 <<< x = W64 0 := by
    change 0#64 <<< x = 0#64
    rw [BitVec.shiftLeft_eq', BitVec.zero_shiftLeft]
  have add (x : w8) : W8 0 + x = x := BitVec.zero_add x
  have bor (x : w64) : W64 0 ||| x = x := BitVec.zero_or
  by_cases hb : t.kind' = W8 1
  · simp only [hb, _root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [shift, add, bor]
    rw [← hb]
    iapply HΦ; iapply (tree_fields K _ _ _).2; iframe; ipureintro; exact Hn
  simp only [hb, decide_false, ↓reduceIte]
  wp_auto
  by_cases he : ctr.toNat = t.depth'.toNat
  · simp only [eq_W64_u8, he, _root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [shift, add]
    iapply HΦ; iapply (tree_fields K _ _ _).2; iframe; ipureintro; exact Hn
  · simp only [eq_W64_u8, he, decide_false, ↓reduceIte]
    wp_auto
    simp only [shift, add, bor]
    iapply HΦ; iapply (tree_fields K _ _ _).2; iframe; ipureintro; exact Hn

/-- On every valid prescribed layout, `Tree.Leaf` returns the specification's
selection, converting the height to a depth and reporting failure with a zero leaf. -/
theorem wpLeafSelect (K : TreeCode) (s : Structure) (ctr : w64) (hv : validStructure s) :
    {{ (True : IProp GF) }}
      (App (Val (prescribedTree s @!! Tree.ty @!! go!"Leaf")) (Val #ctr))
    {{ RET (leafResult (BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [s.Shape', s.Depth'])
          (some ctr.toNat))); True }} := by
  have := K.tree_type; have := K.treeKind_type; have := K.leaf_type
  have hshape : s.Shape' = W8 0 ∨ s.Shape' = W8 1 := hv.imp id And.left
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
  have eta : (⟨s.Shape', s.Depth'⟩ : Structure) = s := rfl
  rw [eta]
  wp_start
  wp_auto
  wp_apply wpMaxStateCounterPtr K t_ptr s _ hv $$ [t] as t
  · iframe
  cases hok : (maxStateCounterGo s).2
  · simp only [Bool.not_false, _root_.true_or, ↓reduceIte]
    wp_auto
    unfold leafResult
    simp only [Option.map_none, Option.getD_none, Option.isSome_none]
    iapply HΦ; itrivial
  simp only [Bool.not_true, Bool.true_eq_false, _root_.false_or]
  wp_auto
  rw [hlast]
  by_cases hgt : (maxStateCounterGo s).1 < ctr.toNat
  · have hz : ((maxStateCounterGo s).1 : Int) < uint.Z ctr := by simp only [uint.Z]; omega
    simp only [hz, _root_.decide_true, hgt, ↓reduceIte]
    wp_auto
    unfold leafResult
    simp only [Option.map_none, Option.getD_none, Option.isSome_none]
    iapply HΦ; itrivial
  have hz : ¬ ((maxStateCounterGo s).1 : Int) < uint.Z ctr := by simp only [uint.Z]; omega
  simp only [hz, decide_false, hgt, ↓reduceIte]
  wp_auto
  wp_apply wpLeafAt K t_ptr _ _ ctr (prescribed_ne_join hv) $$ [t] as t
  · iframe
  have hd := s.Depth'.isLt
  have dep : W8 ((255 - (255 - s.Depth'.toNat) : Nat) : Int) = s.Depth' := by
    apply BitVec.eq_of_toNat_eq
    simp only [W8, BitVec.toNat_ofInt]; omega
  by_cases hb : s.Shape' = W8 1
  · simp only [hb, ↓reduceIte, leafResult, Option.map_some, Option.getD_some,
      Option.isSome_some, leafOfPosition, W64_toNat, dep]
    iapply HΦ; itrivial
  simp only [hb, ↓reduceIte]
  by_cases he : ctr.toNat = s.Depth'.toNat
  · simp only [he, ↓reduceIte, leafResult, Option.map_some, Option.getD_some,
      Option.isSome_some, leafOfPosition, Nat.cast_zero, dep]
    iapply HΦ; itrivial
  · have hle : ctr.toNat ≤ 254 := by
      have hm : (maxStateCounterGo s).1 = s.Depth'.toNat := by
        simp only [maxStateCounterGo]; split_ifs <;> simp_all
      omega
    have dep' : W8 ((255 - (254 - ctr.toNat) : Nat) : Int) = W8 (uint.Z ctr) + W8 1 := by
      apply BitVec.eq_of_toNat_eq
      simp only [W8, uint.Z, BitVec.toNat_add, BitVec.toNat_ofInt]; omega
    simp only [he, ↓reduceIte, leafResult, Option.map_some, Option.getD_some,
      Option.isSome_some, leafOfPosition, Nat.cast_one, dep']
    iapply HΦ; itrivial

/-- Calling `Leaf` through a pointer gives the same selection and preserves the layout. -/
theorem wpLeafSelectPtr (K : TreeCode) (tp : Loc) (s : Structure) (dq : DFrac)
    (ctr : w64) (hv : validStructure s) :
    {{ (tp ↦{dq} prescribedTree s : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType Tree.ty @!! go!"Leaf")) (Val #ctr))
    {{ RET (leafResult (BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [s.Shape', s.Depth'])
          (some ctr.toNat))); tp ↦{dq} prescribedTree s }} := by
  have := K.tree_type; have := K.treeKind_type; have := K.leaf_type
  wp_start as Ht
  wp_auto
  wp_apply wpLeafSelect K s ctr hv
  iapply HΦ; iframe

end
end ShrincsGo
end Perennial
