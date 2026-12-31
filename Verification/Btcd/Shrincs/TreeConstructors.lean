import Shrincs.TreeCode

/-!
  # Constructing prescribed FXMSS trees

  A prescribed tree stores its last counter when constructed. The children
  of a balanced tree are identical, while an unbalanced tree has the Go
  zero value as its right child. The zero value has size zero, unlike a
  depth-zero tree from a constructor.

  Checked claims:
  * `wpUnbalanced` and `wpBalanced` produce the prescribed trees.
  * `wpChildren` returns the two child trees of a prescribed internal node.
  * `wpStructureTree` and `wpTreeStructure` relate layouts to their wire bytes.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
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

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `Unbalanced(d)` stores the depth as its last counter. -/
theorem wpUnbalanced (K : TreeCode) (d : w8) :
    {{ (True : IProp GF) }}
      (App (Val (@! Unbalanced)) (Val #d))
    {{ RET #(prescribedTree ⟨W8 0, d⟩); True }} := by
  have := K.tree_type; have := K.treeKind_type; have := K.Unbalanced_unfold
  wp_start
  wp_auto
  simp only [prescribedTree, show (W8 0 : w8) ≠ W8 1 by decide, ↓reduceIte]
  iapply HΦ; itrivial

/-- For depth at most 32, `Balanced(d)` stores the last index and returns nil error. -/
theorem wpBalanced (K : TreeCode) (d : w8) (hd : d.toNat ≤ 32) :
    {{ (True : IProp GF) }}
      (App (Val (@! Balanced)) (Val #d))
    {{ RET (PairV #(prescribedTree ⟨W8 1, d⟩) #interface.nil); True }} := by
  have := K.tree_type; have := K.treeKind_type; have := K.Balanced_unfold
  wp_start
  wp_auto
  have hz : ¬ uint.Z (W8 32) < uint.Z d := by
    simp only [uint.Z, show (W8 32 : w8).toNat = 32 from rfl]; omega
  simp only [hz, decide_false]
  wp_auto
  rw [shift_sub_one _ (by omega)]
  simp only [prescribedTree, ↓reduceIte]
  iapply HΦ; itrivial

/-- Ownership of a non-null tree splits into ownership of its six fields. -/
theorem tree_fields (K : TreeCode) (tp : Loc) (t : Tree) (dq : DFrac) :
    (tp ↦{dq} t : IProp GF) ⊣⊢
      (structFieldRef Tree go!"kind" tp ↦{dq} t.kind' ∗
        structFieldRef Tree go!"depth" tp ↦{dq} t.depth' ∗
        structFieldRef Tree go!"size" tp ↦{dq} t.size' ∗
        structFieldRef Tree go!"last" tp ↦{dq} t.last' ∗
        structFieldRef Tree go!"left" tp ↦{dq} t.left' ∗
        structFieldRef Tree go!"right" tp ↦{dq} t.right' ∗ ⌜tp ≠ null⌝) := by
  have := K.tree_type; have := K.treeKind_type
  rw [typedPointsto_unseal_eq]
  simp only [typedPointstoDef]
  constructor
  · iintro ⟨⟨Ha, Hb, Hc, Hd, He, Hf, -⟩, %Hn⟩
    iframe
    ipureintro; exact Hn
  · iintro ⟨Ha, Hb, Hc, Hd, He, Hf, %Hn⟩
    isplitl
    · iframe
    · ipureintro; exact Hn

/-- `children()` gives two identical trees below a balanced node and a
shallower left subtree and the zero tree below an unbalanced node. -/
theorem wpChildren (K : TreeCode) (tp : Loc) (t : Tree) (dq : DFrac)
    (hk : t.kind' = W8 0 ∨ t.kind' = W8 1 ∧ t.depth'.toNat ≤ 32)
    (hd : 0 < t.depth'.toNat) :
    {{ (tp ↦{dq} t : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType Tree.ty @!! go!"children")) (Val #()))
    {{ RET (PairV #(prescribedTree ⟨t.kind', t.depth' - W8 1⟩)
        #(if t.kind' = W8 1 then prescribedTree ⟨t.kind', t.depth' - W8 1⟩ else zero_val Tree));
        tp ↦{dq} t }} := by
  have := K.tree_type; have := K.treeKind_type
  wp_start as Ht
  icases (tree_fields K _ _ _).1 $$ Ht with ⟨Hk, Hd, Hs, Hl, Ha, Hb, %Hn⟩
  wp_auto
  rcases hk with hu | ⟨hb, hmax⟩
  · simp only [hu, show (W8 0 : w8) ≠ W8 2 by decide, decide_false,
      show (W8 0 : w8) ≠ W8 1 by decide, ↓reduceIte]
    wp_auto
    wp_apply wpUnbalanced K (t.depth' - W8 1)
    rw [← hu]
    iapply HΦ; iapply (tree_fields K _ _ _).2; iframe; ipureintro; exact Hn
  · simp only [hb, show (W8 1 : w8) ≠ W8 2 by decide, decide_false, ↓reduceIte]
    wp_auto
    have hchild : (t.depth' - W8 1).toNat ≤ 32 := by
      simp only [BitVec.toNat_sub, show (W8 1 : w8).toNat = 1 from rfl]; omega
    wp_apply wpBalanced K _ hchild
    rw [← hb]
    iapply HΦ; iapply (tree_fields K _ _ _).2; iframe; ipureintro; exact Hn

/-- `Structure.Tree()` builds the prescribed layout and returns nil for valid wire bytes. -/
theorem wpStructureTree (K : ShrincsCode) (T : TreeCode) (s : Structure)
    (hv : validStructure s) :
    {{ (True : IProp GF) }}
      (App (Val (s @!! Structure.ty @!! go!"Tree")) (Val #()))
    {{ RET (PairV #(prescribedTree s) #interface.nil); True }} := by
  have := K.structure_type; have := K.shape_type
  have := T.tree_type; have := T.treeKind_type
  wp_start
  wp_auto
  rcases hv with hu | ⟨hb, hd⟩
  · simp only [hu, _root_.decide_true]
    wp_auto
    wp_apply wpUnbalanced T s.Depth'
    rw [← hu]
    iapply HΦ; itrivial
  · simp only [hb, show (W8 1 : w8) ≠ W8 0 by decide, decide_false]
    wp_auto
    wp_apply wpBalanced T s.Depth' hd
    rw [← hb]
    iapply HΦ; itrivial

/-- A non-joined tree returns its kind and depth as its two structure bytes. -/
theorem wpTreeStructure (K : ShrincsCode) (T : TreeCode) (t : Tree) (hk : t.kind' ≠ W8 2) :
    {{ (True : IProp GF) }}
      (App (Val (t @!! Tree.ty @!! go!"Structure")) (Val #()))
    {{ RET #(⟨t.kind', t.depth'⟩ : Structure); True }} := by
  have := K.structure_type; have := K.shape_type
  have := T.tree_type; have := T.treeKind_type
  wp_start
  wp_auto
  simp only [hk, decide_false]
  wp_auto
  iapply HΦ; itrivial

/-- Calling `Structure` through a pointer preserves ownership of the tree. -/
theorem wpTreeStructurePtr (K : ShrincsCode) (T : TreeCode) (tp : Loc) (t : Tree)
    (dq : DFrac) (hk : t.kind' ≠ W8 2) :
    {{ (tp ↦{dq} t : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType Tree.ty @!! go!"Structure")) (Val #()))
    {{ RET #(⟨t.kind', t.depth'⟩ : Structure); tp ↦{dq} t }} := by
  have := K.structure_type; have := K.shape_type
  have := T.tree_type; have := T.treeKind_type
  wp_start as Ht
  wp_auto
  wp_apply wpTreeStructure K T t hk
  iapply HΦ; iframe

end
end ShrincsGo
end Perennial
