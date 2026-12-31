import Shrincs.WotsKeygen
import Shrincs.FxmssTreeFacts
import Shrincs.TreeConstructors

/-!
  # Computing FXMSS nodes under a prescribed layout

  The recursive layout describes the subtree at the current position.
  The leaf secret carries the structure of the whole tree. Go addresses
  WOTS+C with that structure even when the remaining subtree has depth
  zero and the original tree is much deeper.

  Checked claims:
  * `wpFxmssNodeLeaf` returns the spec node at every prescribed leaf.
  * `shl1_u64` and `shl1_add1_u64` give the exact child indices.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- Go's `uint64` shift `x << 1` is `2 * x` when that is below `2 ^ 64`. -/
theorem shl1_u64 (x : w64) (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< W64 1 : w64).toNat = 2 * x.toNat := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
  simp only [show (W64 1 : w64).toNat = 1 from rfl, Nat.shiftLeft_eq]
  omega

/-- Go's `uint64` expression `x << 1 + 1` is `2 * x + 1` when that is below
`2 ^ 64`. -/
theorem shl1_add1_u64 (x : w64) (h : 2 * x.toNat + 1 < 2 ^ 64) :
    (x <<< W64 1 + W64 1 : w64).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_add, shl1_u64 x (by omega), show (W64 1 : w64).toNat = 1 from rfl]
  omega

/-- Go's `uint8` comparison `255 - height == depth` is the natural-number
comparison. -/
theorem depth_eq_u8 (height depth : w8) :
    (W8 255 - height = depth) ↔ 255 - height.toNat = depth.toNat := by
  rw [← BitVec.toNat_inj]
  rw [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl]
  have := height.isLt
  omega

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The bound on an FXMSS node `(index, height)` that `fxmssNode` keeps while
it recurses: the node's depth `255 - height` is at most the tree depth, a
balanced tree's index is below `2 ^ depth`, and an unbalanced tree's index
is 0 or 1. -/
def FxmssNodeInRange (st : Structure) (index : Nat) (height : Nat) : Prop :=
  255 - height ≤ st.Depth'.toNat ∧ height ≤ 255 ∧
    (st.Shape' = W8 1 → index < 2 ^ (255 - height)) ∧ (st.Shape' ≠ W8 1 → index ≤ 1)

/-- At depth zero of the remaining layout, Go computes the WOTS+C leaf of
the original prescribed tree under the original structure bytes. -/
theorem wpFxmssNodeLeaf (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HP : SliceToNodePtrContract (GF := GF))
    (T : TreeCode) (t : Loc) (pkSeed : List UInt8) (pk ls : Loc) (sk : List UInt8)
    (dl : DFrac) (st : Structure) (tp : Loc) (tr : Tree) (dt : DFrac)
    (index : w64) (depth : w8) (hv : validStructure st) (hsk : sk.length = 16)
    (hz : tr.depth' = W8 0)
    (hLeaf : depth = st.Depth' ∨ st.Shape' ≠ W8 1 ∧ index.toNat = 1) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ chainStartsState ∗ chainEndsState ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗ tp ↦{dt} tr : IProp GF) }}
      (App (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"fxmssNode"))
        (Val #pk)) (Val #ls)) (Val #tp)) (Val #index)) (Val #depth))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk index.toNat (255 - depth.toNat)
        pkSeed (decide (st.Shape' = W8 1)) st.Depth'.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗ ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        tp ↦{dt} tr }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.leafSecret_type
  have := K.shape_type; have := K.structure_type
  have := T.tree_type; have := T.treeKind_type
  have hs : st.Shape' = W8 0 ∨ st.Shape' = W8 1 := hv.imp_right And.left
  iintro %Φ ⟨#Hpkg, Hr, #Hstart, #Hend, Hls, Htr⟩ HΦ
  wp_method_call
  wp_call
  icases (tree_fields T _ _ _).1 $$ Htr with ⟨Hk, Hd, Hz, Hl, Ha, Hb, %Hn⟩
  wp_auto
  simp only [hz, _root_.decide_true]
  wp_auto
  wp_apply wpWotsCPubKey marshaled H HP t pkSeed ls sk dl (W8 255 - depth) index st hsk hs
    $$ [Hr Hls] as ⟨Hr, Hls⟩
  · iframe Hstart Hend; iframe
  have he : (W8 255 - depth).toNat = 255 - depth.toNat := by
    rw [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 by rfl]; have := depth.isLt; omega
  rw [he]
  have hpos : depth.toNat = st.Depth'.toNat ∨
      (!decide (st.Shape' = W8 1) ∧ index.toNat = 1) := by
    rcases hLeaf with hLeaf | ⟨hLeaf, hi⟩
    · exact .inl (congrArg BitVec.toNat hLeaf)
    · exact .inr ⟨by simp only [hLeaf, decide_false, Bool.not_false], hi⟩
  rw [fxmss_leaf _ _ _ _ _ _ hpos (by have := depth.isLt; omega)]
  iapply HΦ; iframe
  iapply (tree_fields T _ _ _).2; rw [hz]; iframe; ipureintro; exact Hn

end
end ShrincsGo
end Perennial
