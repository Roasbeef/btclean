import Shrincs.NewNodeCache
import Shrincs.TreeCacheable
import Shrincs.ParLeaves
import Shrincs.VerifyStateless

/-!
  # Installing the node cache on an existing key

  Parsed keys keep the stateful root from the wire. The installer only
  attaches a cache if the root calculated from the seeds matches that root.

  Checked claims:
  * `wpBuildNodeCache` covers empty trees, unsupported depths, a mismatching
    root, and successful installation.
  * `wpBuildNodeCache_existing` leaves an installed cache alone.
-/

namespace Perennial.ShrincsGo
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open github_com.btcsuite.btcd.shrincs

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [sync.Assumptions]

/-- A repeated call returns nil and preserves the original key and cache pointer. -/
theorem wpBuildNodeCache_existing (K : ShrincsCode) (T : TreeCode) (C : KeyCode)
    (sk : Loc) (v : PrivateKey) (hc : v.cache' ≠ null) :
    {{ (sk ↦ v : IProp GF) }}
      (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"BuildNodeCache")) (Val #()))
    {{ RET #interface.nil; sk ↦ v }} := by
  have := K.node_type; have := K.publicKey_type; have := K.privateKey_type
  have := K.structure_type; have := K.shape_type; have := K.leafSecret_type
  have := T.tree_type; have := T.treeKind_type; have := C.cache_type
  wp_start as Hsk
  icases (privateKey_fields K T C _ _ _).1 $$ Hsk with
    ⟨Hsks, Hskp, Hpub, Htree, Hleaf, Hcache, Honce, Hleaves, %Hnn⟩
  wp_auto
  simp only [hc, decide_false, Bool.not_false]
  wp_auto
  iapply HΦ
  iapply (privateKey_fields K T C _ _ _).2
  iframe
  ipureintro; exact Hnn

/-- The installer preserves the key on error or at depth zero. Otherwise the
installed cache owns exactly the nodes used by the authentication path. -/
theorem wpBuildNodeCache (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (MP : MaxProcsContract (GF := GF))
    (T : TreeCode) (C : KeyCode) (CC : CacheCode) (HE : ArrayEqSemantics)
    (sk : Loc) (ss prf pk sl sf : List UInt8) (st : Structure) (once : sync.Once)
    (xs : GoSlice) (hv : validStructure st) (hss : ss.length = 16) (hpk : pk.length = 16)
    (eU eM : GoInterface) (heU : eU ≠ interface.nil) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        globalAddr ErrNodeCacheUnsupported ↦□ eU ∗ globalAddr ErrNodeCacheMismatch ↦□ eM ∗
        sk ↦ privateKeyMk ss prf pk sl sf st once xs : IProp GF) }}
      (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"BuildNodeCache")) (Val #()))
    {{ (e : GoInterface), RET #e;
        if st.Depth' = W8 0 then ⌜e = interface.nil⌝ ∗
          sk ↦ privateKeyMk ss prf pk sl sf st once xs
        else if st.Shape' = W8 1 ∧ 30 < st.Depth'.toNat then ⌜e = eU⌝ ∗
          sk ↦ privateKeyMk ss prf pk sl sf st once xs
        else if (BtcLean.Shrincs.fxmssNode ss 0 255 pk (decide (st.Shape' = W8 1))
            st.Depth'.toNat == sf) = true then
          ⌜e = interface.nil⌝ ∗ ∃ c, sk ↦ { privateKeyMk ss prf pk sl sf st once xs with
            cache' := c } ∗ ownCache st ss pk c
        else ⌜e = eM⌝ ∗ sk ↦ privateKeyMk ss prf pk sl sf st once xs }} := by
  have K := H.code
  have := K.node_type; have := K.publicKey_type; have := K.privateKey_type
  have := K.structure_type; have := K.shape_type; have := K.leafSecret_type
  have := T.tree_type; have := T.treeKind_type; have := C.cache_type
  have := CC.nodePos_type; have := CC.balancedCache_type; have := CC.subtreeBuild_type
  unfold ArrayEqSemantics at HE
  iintro %Φ ⟨#Hpkg, #Hstart, #Hend, #Hu, #Hm, Hsk⟩ HΦ
  wp_method_call
  wp_call
  icases (privateKey_fields K T C _ _ _).1 $$ Hsk with
    ⟨Hsks, Hskp, Hpub, Htree, Hleaf, Hcache, Honce, Hleaves, %Hnn⟩
  icases (publicKey_fields K _ _ _).1 $$ Hpub with ⟨Hpk, Hsl, Hsf, %Hpn⟩
  simp only [privateKeyMk, publicKeyOf]
  wp_auto
  wp_apply wpCacheablePtr T _ st _ $$ [Htree] as Htree
  · iframe
  ihave Hkey : iprop(∀ cache : Loc,
      structFieldRef PublicKey go!"pkSeed" (structFieldRef PrivateKey go!"pub" sk)
        ↦ (array.mk 16 (ofU8 pk) : node) -∗
      structFieldRef PublicKey go!"sfRoot" (structFieldRef PrivateKey go!"pub" sk)
        ↦ (array.mk 16 (ofU8 sf) : node) -∗
      structFieldRef PrivateKey go!"tree" sk ↦ prescribedTree st -∗
      structFieldRef PrivateKey go!"leaf" sk ↦ leafSecret.mk (array.mk 16 (ofU8 ss)) st -∗
      structFieldRef PrivateKey go!"cache" sk ↦ cache -∗
      sk ↦ { privateKeyMk ss prf pk sl sf st once xs with cache' := cache })
      $$ [Hsks Hskp Hsl Honce Hleaves]
  · iintro %cache Hpk Hsf Htree Hleaf Hcache
    have hp := publicKey_fields (GF := GF) K (structFieldRef PrivateKey go!"pub" sk)
      (publicKeyOf pk sl sf) (DFrac.own 1)
    have hq := privateKey_fields (GF := GF) K T C sk
      { privateKeyMk ss prf pk sl sf st once xs with cache' := cache } (DFrac.own 1)
    simp only [privateKeyMk, publicKeyOf] at hp hq ⊢
    ihave Hpub := hp.2 $$ [Hpk Hsl Hsf]
    · iframe; ipureintro; exact Hpn
    iapply hq.2
    iframe
    ipureintro; exact Hnn
  simp only [privateKeyMk, publicKeyOf]
  by_cases hd : st.Depth' = W8 0
  · simp only [hd, ↓reduceIte]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iapply Hkey $$ Hpk Hsf Htree Hleaf Hcache
  simp only [hd, ↓reduceIte]
  wp_auto
  wp_apply wpNewNodeCache H M HP (wpParLeaves H M MP) T CC pk _ _ _ ss _ st _ _ eU heU hv hd
    hss hpk $$ [Hpk Hleaf Htree] as %c ⟨Hpk, Hleaf, Htree, Hfresh⟩
  · iframe; iframe Hstart Hend Hu
  by_cases hu : st.Shape' = W8 1 ∧ 30 < st.Depth'.toNat
  · obtain ⟨i, rfl⟩ : ∃ i, eU = GoInterface.ok i := by
      cases eU with
      | nil => exact absurd rfl heU
      | ok i => exact ⟨i, rfl⟩
    simp only [hu, _root_.and_self, ↓reduceIte]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iapply Hkey $$ Hpk Hsf Htree Hleaf Hcache
  simp only [hu, ↓reduceIte]
  unfold freshCache
  icases Hfresh with ⟨%nc, Hnc, %hnew, Hmaps⟩
  icases (nodeCache_fields K CC _ _).1 $$ Hnc with ⟨Hmu, Hr, Hfixed, Hbal, %Hcn⟩
  wp_auto
  rw [hnew.2, node_eq_decide]
  by_cases he : (BtcLean.Shrincs.fxmssNode ss 0 255 pk (decide (st.Shape' = W8 1))
      st.Depth'.toNat == sf) = true
  · simp only [he, Bool.not_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iexists c
    isplitl [Hkey Hpk Hsf Htree Hleaf Hcache]
    · iapply Hkey $$ Hpk Hsf Htree Hleaf Hcache
    unfold ownCache
    iexists nc
    iframe Hmaps
    isplitl [Hmu Hr Hfixed Hbal]
    · iapply (nodeCache_fields K CC _ _).2
      rw [hnew.2]
      iframe
      ipureintro; exact Hcn
    ipureintro; exact hnew.1
  simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
  wp_auto
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iapply Hkey $$ Hpk Hsf Htree Hleaf Hcache

end Perennial.ShrincsGo
