import Shrincs.TreeConstructors

/-!
  # Eligibility for a stateful cache

  The Go cache option has no effect on a tree without stateful leaves.

  Checked claims:
  * `wpCacheable` and `wpCacheablePtr` test the prescribed depth against zero.
-/

namespace Perennial.ShrincsGo
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.shrincs

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Go enables a node cache exactly when the prescribed depth is nonzero. -/
theorem wpCacheable (T : TreeCode) (st : Structure) :
    {{ (True : IProp GF) }}
      (App (Val ((prescribedTree st) @!! Tree.ty @!! go!"cacheable")) (Val #()))
    {{ RET #(decide (st.Depth' ≠ W8 0)); True }} := by
  have := T.tree_type; have := T.treeKind_type
  wp_start
  wp_auto
  have h : (uint.Z (W8 0) < uint.Z st.Depth') ↔ st.Depth' ≠ W8 0 := by
    rw [Ne, ← BitVec.toNat_inj]
    simp only [uint.Z, show (W8 0 : w8).toNat = 0 from rfl]; omega
  rw [decide_eq_decide.mpr h]
  iapply HΦ; itrivial

/-- The pointer method tests the same depth and preserves the tree. -/
theorem wpCacheablePtr (T : TreeCode) (tp : Loc) (st : Structure) (dt : DFrac) :
    {{ (tp ↦{dt} prescribedTree st : IProp GF) }}
      (App (Val (tp @!! go.GoType.PointerType Tree.ty @!! go!"cacheable")) (Val #()))
    {{ RET #(decide (st.Depth' ≠ W8 0)); tp ↦{dt} prescribedTree st }} := by
  have := T.tree_type; have := T.treeKind_type
  wp_start as Ht
  wp_auto
  wp_apply wpCacheable T st
  iapply HΦ; iframe

end Perennial.ShrincsGo
