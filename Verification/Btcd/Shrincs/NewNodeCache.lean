import Shrincs.FreshCache
import Shrincs.CacheBuildBalanced
import Shrincs.CacheBuildFixed

/-!
  # Constructing the node cache

  Both cache constructors called from Go use ten bottom levels. A balanced
  layout that needs more than twenty additional levels is unsupported.
  The unbalanced layout stores two map entries per positive depth.

  Checked claims:
  - `wpNewNodeCache` constructs a cache with the correct root and cached
    siblings or returns the unsupported-depth error.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [sync.Assumptions]

/-- The constructor returns the unsupported-cache error for balanced depths
above thirty. For other nonempty prescribed layouts it returns a fresh cache
whose root and sibling nodes agree with the specification. -/
theorem wpNewNodeCache (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (CC : CacheCode) (pkSeed : List UInt8) (pk : Loc) (dk : DFrac) (ls : Loc)
    (sk : List UInt8) (dl : DFrac) (st : Structure) (tp : Loc) (dt : DFrac)
    (eU : GoInterface) (heU : eU ≠ interface.nil)
    (hv : validStructure st) (hne : st.Depth' ≠ W8 0) (hsk : sk.length = 16)
    (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗ globalAddr ErrNodeCacheUnsupported ↦□ eU ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        tp ↦{dt} prescribedTree st : IProp GF) }}
      (App (App (App (App (Val (@! newNodeCache)) (Val #pk)) (Val #ls))
        (Val #tp)) (Val #(W8 10)))
    {{ (c : Loc), RET (PairV #c #(if st.Shape' = W8 1 ∧ 30 < st.Depth'.toNat then eU
        else interface.nil));
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗ tp ↦{dt} prescribedTree st ∗
        if st.Shape' = W8 1 ∧ 30 < st.Depth'.toNat then ⌜c = null⌝
        else freshCache st sk pkSeed c }} := by
  have K := H.code
  have := K.node_type; have := K.hasher_type; have := K.leafSecret_type
  have := K.shape_type; have := K.structure_type
  have := T.tree_type; have := T.treeKind_type
  have := CC.nodeCache_type; have := CC.nodePos_type; have := CC.balancedCache_type
  have := CC.subtreeBuild_type; have := intoValInjNodePos (GF := GF)
  have := CC.newNodeCache_unfold
  wp_start as ⟨#Hstart, #Hend, #Hu, Hpk, Hls, Htr⟩
  wp_auto
  wp_apply wp_map_make1 (K := nodePos) (V := node) nodePos.ty node.ty as %fm Hmap
  wp_apply wp_map_make1 (K := nodePos) (V := Loc) nodePos.ty
    (go.GoType.PointerType balancedCache.ty) as %bm Hbmap
  wp_apply wpNewHasher K H.sha H.generic M pk pkSeed dk $$ [Hpk] as %t ⟨Hpk, Hr⟩
  · iframe
  let init := nodeCache.mk zeroValDef zeroValDef fm bm
  have hf := nodeCache_fields (GF := GF) K CC «$r0_ptr» init
  simp only [init] at hf
  icases hf.1 $$ «$r0» with ⟨Hmu, Hroot, Hfixed, Hbalanced, %hn⟩
  unfold freshCache cacheMaps
  rcases hv with hs | ⟨hs, hD⟩
  · wp_apply wpCacheBuildFixed H M HP PL T CC «$r0_ptr» t fm pkSeed pk dk ls sk dl st
      tp dt hs hne hsk hpk $$ [Hr Hpk Hls Htr Hfixed Hmap]
      as ⟨Hpk, Hls, Htr, Hfixed, %m, Hmap, %hm⟩
    · iframe Hstart Hend; iframe
    have hnb : st.Shape' ≠ W8 1 := fun he =>
      (by decide : (W8 0 : w8) ≠ W8 1) (hs.symm.trans he)
    simp only [hnb, decide_false, _root_.false_and, ↓reduceIte]
    iapply HΦ
    iframe Hpk Hls Htr
    let nc := nodeCache.mk zeroValDef (array.mk 16 (ofU8
      (BtcLean.Shrincs.fxmssNode sk 0 255 pkSeed false st.Depth'.toNat))) fm bm
    iexists nc
    isplitl [Hmu Hroot Hfixed Hbalanced]
    · iapply (nodeCache_fields K CC _ _).2
      simp only [nc]
      iframe; ipureintro; exact hn
    isplit
    · ipureintro; exact ⟨rfl, rfl⟩
    iexists m, (∅ : GMap nodePos Loc)
    simp only [nc]
    iframe
    ipureintro; exact hm
  · wp_apply wpCacheBuildBalanced H M HP PL T CC «$r0_ptr» t bm pkSeed pk dk ls sk dl st
      tp dt eU heU hs hD hne hsk hpk $$ [Hpk Hls Htr Hbalanced Hbmap]
      as %root ⟨Hpk, Hls, Htr, Hbalanced, Hresult⟩
    · iframe Hstart Hend Hu; iframe
    by_cases hb : st.Depth'.toNat ≤ 30
    · simp only [hb, ↓reduceIte]
      wp_auto
      icases Hresult with ⟨%hr, %m, %bc, Hbmap, %hm, Hbc⟩
      have hsup : ¬30 < st.Depth'.toNat := Nat.not_lt.mpr hb
      simp only [hsup, _root_.and_false, ↓reduceIte, decide_eq_true hs]
      iapply HΦ
      iframe Hpk Hls Htr
      let nc := nodeCache.mk zeroValDef root fm bm
      iexists nc
      isplitl [Hmu Hroot Hfixed Hbalanced]
      · iapply (nodeCache_fields K CC _ _).2
        simp only [nc]
        iframe; ipureintro; exact hn
      isplit
      · ipureintro; exact ⟨rfl, hr⟩
      iexists (∅ : GMap nodePos node), m
      simp only [nc, hs, hne, ne_eq, not_false_eq_true, _root_.and_self, ↓reduceIte]
      iframe
      ipureintro; exact hm
    · obtain ⟨i, rfl⟩ : ∃ i, eU = GoInterface.ok i := by
        cases eU with
        | nil => exact absurd rfl heU
        | ok i => exact ⟨i, rfl⟩
      simp only [hb, ↓reduceIte]
      wp_auto
      simp only [hs, Nat.lt_of_not_ge hb, _root_.and_self, ↓reduceIte]
      iapply HΦ
      iframe
      ipureintro; rfl

end ShrincsGo
end Perennial
