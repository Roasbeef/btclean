import Shrincs.CacheRep
import Shrincs.NewBalancedCache
import Shrincs.NewHasher
import Shrincs.Parallel

/-!
  # Construction of the balanced FXMSS node cache

  The prescribed tree has a single balanced subtree rooted at depth zero.
  For this layout the top row contains the FXMSS root. The constructor
  rejects a top part deeper than twenty levels.

  Checked claims:
  - `wpCacheBuildBalanced` proves that the cache holds its balanced subtree
    at the root and that construction returns the correct node or error.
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

/-- Building the cache at a balanced root stores the balanced subtree and
returns the specification root for supported depths, and otherwise returns
the package's unsupported-cache error. -/
theorem wpCacheBuildBalanced (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (CC : CacheCode) (c t bm : Loc) (pkSeed : List UInt8) (pk : Loc) (dk : DFrac)
    (ls : Loc) (sk : List UInt8) (dl : DFrac) (st : Structure) (tp : Loc) (dt : DFrac)
    (eU : GoInterface) (heU : eU ≠ interface.nil)
    (hs : st.Shape' = W8 1) (hD : st.Depth'.toNat ≤ 32) (hne : st.Depth' ≠ W8 0)
    (hsk : sk.length = 16) (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗ globalAddr ErrNodeCacheUnsupported ↦□ eU ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗ tp ↦{dt} prescribedTree st ∗
        structFieldRef nodeCache go!"balanced" c ↦ bm ∗
        ownMap bm (DFrac.own 1) (∅ : GMap nodePos Loc) : IProp GF) }}
      (App (App (App (App (App (App (App
        (Val (c @!! go.GoType.PointerType nodeCache.ty @!! go!"build"))
        (Val #t)) (Val #pk)) (Val #ls)) (Val #tp)) (Val #(W64 0))) (Val #(W8 0))) (Val #(W8 10)))
    {{ (root : node), RET (PairV #root #(if st.Depth'.toNat ≤ 30 then interface.nil else eU));
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗ tp ↦{dt} prescribedTree st ∗
        structFieldRef nodeCache go!"balanced" c ↦ bm ∗
        if st.Depth'.toNat ≤ 30 then
          ⌜root = array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk 0 255 pkSeed true
            st.Depth'.toNat))⌝ ∗
          ∃ (m : GMap nodePos Loc) (bc : Loc), ownMap bm (DFrac.own 1) m ∗
            ⌜m !! nodePos.mk (W8 0) (W64 0) = some bc⌝ ∗ ownBalanced st sk pkSeed bc
        else ⌜root = zero_val node⌝ }} := by
  have K := H.code
  have := K.node_type; have := K.hasher_type; have := K.leafSecret_type
  have := K.shape_type; have := K.structure_type
  have := T.tree_type; have := T.treeKind_type
  have := CC.nodeCache_type; have := CC.nodePos_type; have := CC.balancedCache_type
  have := CC.subtreeBuild_type; have := intoValInjNodePos (GF := GF)
  iintro %Φ ⟨#Hpkg, #Hstart, #Hend, #Hu, Hpk, Hls, Htr, Hbm, Hmap⟩ HΦ
  have tf := tree_fields (GF := GF) T tp (prescribedTree st) dt
  simp only [show (prescribedTree st).depth' = st.Depth' from rfl,
    show (prescribedTree st).kind' = st.Shape' from rfl] at tf
  icases tf.1 $$ Htr with ⟨Hkind, Hd, Hsz, Hlast, HL, HR, %Hne⟩
  wp_method_call
  wp_call
  wp_auto
  simp only [hne, decide_false]
  wp_auto
  simp only [decide_eq_true hs]
  wp_auto
  wp_apply wpNewBalancedCache H M HP PL CC pkSeed pk dk ls sk dl st eU hs hD hsk hpk
    $$ [Hpk Hls] as %bc ⟨Hpk, Hls, Hbc⟩
  · iframe Hstart Hend Hu; iframe
  ihave Htr := tf.2 $$ [Hkind Hd Hsz Hlast HL HR]
  · iframe; ipureintro; exact Hne
  by_cases hb : st.Depth'.toNat ≤ 30
  · simp only [hb, ↓reduceIte]
    wp_auto
    wp_apply wp_mapInsert nodePos.ty bm _ _ bc $$ Hmap with Hmap
    icases ownBalanced_top st sk pkSeed bc $$ Hbc with
      ⟨Hbc, %top, %rl, %root, #Htop, #Hrows, %hr, #Hroot⟩
    wp_auto
    ihave %Hrl := ownSlice_len _ _ _ $$ Hrows
    have hr0 := (List.getElem?_eq_some_iff.mp hr).choose
    have hh : rl.length = (sint.Z top.len).toNat := Hrl.1
    have hb' : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z top.len := by
      rw [show sint.Z (W64 0) = 0 from rfl]; omega
    simp only [hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index (t := node.ty.SliceType) top (sint.Z (W64 0)) _ _ root
      hb'.1 $$ [Hrows] as -
    · iframe Hrows; ipureintro; exact hr
    ihave %Htl := ownSlice_len _ _ _ $$ Hroot
    have htl : 1 = (sint.Z root.len).toNat := Htl.1
    have hb'' : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z root.len := by
      rw [show sint.Z (W64 0) = 0 from rfl]; omega
    simp only [hb'', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index (t := node.ty) root (sint.Z (W64 0)) _ _
      (array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk 0 255 pkSeed true st.Depth'.toNat)))
      hb''.1 $$ [Hroot] as -
    · iframe Hroot; ipureintro; rfl
    iapply HΦ
    iframe
    isplit
    · ipureintro; rfl
    ipureintro; exact GMap.lookup_insert ..
  · obtain ⟨i, rfl⟩ : ∃ i, eU = GoInterface.ok i := by
      cases eU with
      | nil => exact absurd rfl heU
      | ok i => exact ⟨i, rfl⟩
    simp only [hb, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; rfl

end ShrincsGo
end Perennial
