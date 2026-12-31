import Shrincs.TreeCode
import Shrincs.VerifyParts

/-!
  # Stateful signature capacity

  The index is at most four bytes long. Each level of the authentication
  path contributes sixteen bytes, even for an unbalanced tree deeper than
  the index width.

  Checked claims:
  * `wpLeafSignatureSize` computes the size from the depth.
  * `wpLeafSignatureSizePtr` preserves the leaf through the pointer method.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A signature has 531 fixed bytes, the leaf index and a 16-byte node per level. -/
theorem wpLeafSignatureSize (K : ShrincsCode) (T : TreeCode) (l : Leaf) :
    {{ (True : IProp GF) }}
      (App (Val (l @!! Leaf.ty @!! go!"SignatureSize")) (Val #()))
    {{ RET #(W64 ((531 + (min l.depth'.toNat 32 + 7) / 8 + 16 * l.depth'.toNat : Nat) : Int));
        True }} := by
  have := T.leaf_type
  wp_start
  wp_auto
  wp_apply wpLeafIndexSize K l.depth'
  have hcap : W64 17 + W64 ((min l.depth'.toNat 32 + 7) / 8 : Nat) + W64 2 + W64 512 +
      W64 (uint.Z l.depth') * W64 16 =
        W64 ((531 + (min l.depth'.toNat 32 + 7) / 8 + 16 * l.depth'.toNat : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq
    simp only [uint.Z, W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofInt]
    push_cast
    have := l.depth'.isLt
    omega
  rw [hcap]
  iapply HΦ; itrivial

/-- The signature size through a pointer is the same and the method preserves the leaf. -/
theorem wpLeafSignatureSizePtr (K : ShrincsCode) (T : TreeCode) (p : Loc) (l : Leaf)
    (dq : DFrac) :
    {{ (p ↦{dq} l : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Leaf.ty @!! go!"SignatureSize")) (Val #()))
    {{ RET #(W64 ((531 + (min l.depth'.toNat 32 + 7) / 8 + 16 * l.depth'.toNat : Nat) : Int));
        p ↦{dq} l }} := by
  have := T.leaf_type
  wp_start as Hl
  wp_auto
  wp_apply wpLeafSignatureSize K T l
  iapply HΦ; iframe

end
end ShrincsGo
end Perennial
