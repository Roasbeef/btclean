import Shrincs.Code

/-!
  # The code assumptions for prescribed FXMSS trees

  The tree proofs use the generated type facts and the translations of both
  constructors. The method bodies come from the generated type assumptions.

  Checked claims:
  * `prescribed_ne_join` excludes joined trees for both prescribed shapes.
-/

namespace Perennial.ShrincsGo
open github_com.btcsuite.btcd.shrincs

/-- The tree and leaf types and constructors have their generated definitions. -/
structure TreeCode [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] : Prop where
  /-- The tree kind has the generated underlying byte type. -/
  treeKind_type : treeKind.TypeAssumptions
  /-- The tree has the generated fields and methods. -/
  tree_type : Tree.TypeAssumptions
  /-- The leaf has the generated fields and methods. -/
  leaf_type : Leaf.TypeAssumptions
  /-- Calling Unbalanced executes the generated body. -/
  Unbalanced_unfold : FuncUnfold Unbalanced [] Unbalanced.impl
  /-- Calling Balanced executes the generated body. -/
  Balanced_unfold : FuncUnfold Balanced [] Balanced.impl

section
variable [GooseExts]

/-- A prescribed structure is unbalanced, or balanced with depth at most 32. -/
abbrev validStructure (s : Structure) : Prop :=
  s.Shape' = W8 0 ∨ s.Shape' = W8 1 ∧ s.Depth'.toNat ≤ 32

/-- A prescribed layout stores its last counter and its two-byte encoding size. -/
noncomputable def prescribedTree (s : Structure) : Tree :=
  ⟨s.Shape', s.Depth', W16 2, if s.Shape' = W8 1 then
    W64 ((2 ^ s.Depth'.toNat - 1 : Nat) : Int) else W64 (uint.Z s.Depth'), null, null⟩

/-- The prescribed shapes have a tree kind distinct from a join. -/
theorem prescribed_ne_join {s : Structure} (h : validStructure s) :
    (prescribedTree s).kind' ≠ W8 2 := by
  intro hj
  rcases h with hu | ⟨hb, -⟩
  · exact (by decide : (W8 0 : w8) ≠ W8 2) (hu.symm.trans hj)
  · exact (by decide : (W8 1 : w8) ≠ W8 2) (hb.symm.trans hj)

end
end Perennial.ShrincsGo
