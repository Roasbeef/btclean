import Shrincs.CacheCode
import Perennial.Golang.Theory.Map

/-!
  # Map keys in the FXMSS node cache

  The cache indexes both maps by the pair of a depth and an index.
  Comparing these two fields suffices to justify Go's map operations.

  Checked claims:
  - The Go value encoding of a node position is injective.
  - A Go comparison of two positions decides equality of their Lean values.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts]

/-- Positions are equal if and only if both fields agree. -/
instance instDecidableEqNodePos : DecidableEq nodePos := fun a b =>
  decidable_of_iff (a.depth' = b.depth' ∧ a.index' = b.index') (by
    cases a; cases b; exact nodePos.mk.injEq .. |>.symm.to_iff)

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [hpos : nodePos.TypeAssumptions]

include hpos in
omit [GooseSemantics] in
/-- Different node positions have distinct Go values. -/
theorem intoValInjNodePos : go.IntoValInj nodePos := by
  constructor
  · intro a b he
    have hd := (nodePos.TypeAssumptions.get_depth a).isGoStep_det_internal.isGoStep_pure_det
    have hi := (nodePos.TypeAssumptions.get_index a).isGoStep_det_internal.isGoStep_pure_det
    rw [he, (nodePos.TypeAssumptions.get_depth b).isGoStep_det_internal.isGoStep_pure_det] at hd
    rw [he, (nodePos.TypeAssumptions.get_index b).isGoStep_det_internal.isGoStep_pure_det] at hi
    have hde := go.intoVal_inj (Expr.Val.inj (congrFun hd (Val #b.depth') ▸ rfl))
    have hie := go.intoVal_inj (Expr.Val.inj (congrFun hi (Val #b.index') ▸ rfl))
    cases a; cases b; simp_all

/-- Go equality of node positions compares the depth and the index. -/
instance instSafeMapKeyNodePos (k : nodePos) : SafeMapKey (GF := GF) nodePos.ty k where
  key_ok := trivial
  wp_go_eq_map_key k' _ s E Φ := by
    iintro HΦ
    wp_auto
    by_cases h : k.depth' = k'.depth'
    · have he : k = k' ↔ k.index' = k'.index' := by
        cases k; cases k'; simp_all
      simp only [h, _root_.decide_true, he]
      wp_auto
      iapply HΦ
    · have he : k ≠ k' := fun he => h (congrArg nodePos.depth' he)
      simp only [h, decide_false, he]
      wp_auto
      iapply HΦ


end ShrincsGo
end Perennial
