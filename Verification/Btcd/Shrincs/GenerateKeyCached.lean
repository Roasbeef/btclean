import Shrincs.TreeCacheable
import Shrincs.GenerateKey
import Shrincs.NewNodeCache

/-!
  # Public key generation with a node cache

  The option returned by `WithNodeCache` enables caching during the option
  loop. An empty tree skips the cache. A balanced tree with more than thirty
  levels returns the unsupported-depth error. Both successful paths return
  the same key material as the specification.

  Checked claims:
  * `wpWithNodeCache` establishes the behavior of the option closure.
  * `wpGenerateKeyCachedReady` also proves the top layer has been initialized.
  * `wpGenerateKeyCached` checks the public entry point and both error paths.
  * `wpGenerateKeyCached_of` supplies the worker and initialization proofs.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [sync.Assumptions]

/-- Calling this option sets the cache flag on the options record. -/
noncomputable def cacheOptionFn (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (o : Loc) (so : keyOptions) (Φ : val → IProp GF),
    o ↦ so -∗ (o ↦ keyOptions.mk true -∗ Φ #()) -∗ WP (App (Val #f) (Val #o)) {{ Φ }})

omit [sync.Assumptions] in
/-- Go returns an option that enables node caching. -/
theorem wpWithNodeCache (G : GenerateCode) (CC : CacheCode) :
    {{ (True : IProp GF) }}
      (App (Val (@! WithNodeCache)) (Val #()))
    {{ (f : GoFunc), RET #f; cacheOptionFn f }} := by
  have := CC.WithNodeCache_unfold; have := G.keyOption_type; have := G.keyOptions_type
  wp_start
  wp_auto
  iapply HΦ
  unfold cacheOptionFn
  imodintro
  iintro %o %so %Φ' Ho HΦ'
  wp_auto
  iapply HΦ'
  iframe

set_option maxHeartbeats 3200000 in
-- The option loop and two root computations run inside the same public call.
/-- With the cache option, Go checks seed length before cache support. On
success the key has the specification bytes and a completed top layer. A
nonempty tree also has a cache. -/
theorem wpGenerateKeyCachedReady
    (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (T : TreeCode) (C : KeyCode) (G : GenerateCode) (HP : SliceToNodePtrContract (GF := GF))
    (PL : ParLeavesContract (GF := GF) marshaledSha256) (O : OnceContract (GF := GF))
    (HC : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty))
    (seed : GoSlice) (sd : List UInt8) (dq : DFrac) (st : Structure) (hv : validStructure st)
    (CC : CacheCode) (opts : GoSlice) (f : GoFunc) (dop : DFrac)
    (eSeed eU : GoInterface) (heU : eU ≠ interface.nil) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗ seed ↦*{dq} ofU8 sd ∗
        globalAddr ErrInvalidSeedSize ↦□ eSeed ∗ globalAddr ErrNodeCacheUnsupported ↦□ eU ∗
        opts ↦*{dop} [f] ∗ cacheOptionFn f : IProp GF) }}
      (App (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #(prescribedTree st)))
        (Val #opts))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); seed ↦*{dq} ofU8 sd ∗
        opts ↦*{dop} [f] ∗ if sd.length ≠ 48 then ⌜l = null ∧ e = eSeed⌝ else
        if st.Shape' = W8 1 ∧ 30 < st.Depth'.toNat then ⌜l = null ∧ e = eU⌝ else
        match BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) with
        | .error _ => False
        | .ok (seckey, pubkey) => ⌜e = interface.nil⌝ ∗
            ∃ (once : sync.Once) (leaves : GoSlice) (cache : Loc),
              ⌜once.done'.v' ≠ W32 0⌝ ∗
              l ↦ { privateKeyOf seckey pubkey st once leaves with cache' := cache } ∗
              topCache once leaves (BtcLean.Shrincs.slice sd 0 16) (BtcLean.Shrincs.slice sd 32 48)
                (DFrac.own 1) ∗
              if st.Depth' = W8 0 then ⌜cache = null⌝ else
                ⌜cache ≠ null⌝ ∗ ownCache st (BtcLean.Shrincs.slice sd 0 16)
                  (BtcLean.Shrincs.slice sd 32 48) cache }} := by
  have K := H.code
  have := K.GenerateKey_unfold; have := K.privateKey_type; have := K.publicKey_type
  have := K.structure_type; have := K.shape_type; have := K.node_type; have := K.hasher_type
  have := T.tree_type; have := T.treeKind_type; have := K.leafSecret_type
  have := C.cache_type; have := C.mode_type
  have := G.keyOption_type; have := G.keyOptions_type; have := G.generateKey_unfold
  have := CC.nodeCache_type
  unfold cacheOptionFn
  wp_start as ⟨#Hstarts, #Hends, Hseed, #Hg1, #HeU, Ho, #Hfn⟩
  ihave %Hsl := ownSlice_len $$ Hseed
  wp_auto
  wp_func_call
  wp_call
  simp only [ModeBoth]
  wp_auto
  ihave %Hol := ownSlice_len $$ Ho
  have hol : sint.Z opts.len = 1 := by
    have : 1 = (sint.Z opts.len).toNat := Hol.1
    omega
  ihave IH : iprop(∃ (n : w64) (fv : GoFunc),
      "i" ∷ i_ptr ↦ n ∗ "opt" ∷ opt_ptr ↦ fv ∗
      "o" ∷ o_ptr ↦ keyOptions.mk (decide (sint.Z n = 1)) ∗
      "Ho" ∷ opts ↦*{dop} [f] ∗ "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ 1⌝)
      $$ [i opt o Ho]
  · iexists (W64 0), (zero_val GoFunc)
    iframe
    ipureintro; decide
  wp_for IH
  wp_if_destruct
  · have hn : sint.Z n = 0 := by omega
    have hb : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z opts.len := by omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index opts (sint.Z n) [f] dop f Hn.1 $$ [Ho] with Ho
    · iframe; ipureintro; rw [hn]; rfl
    wp_bind (App (Val #f) (Val #o_ptr))
    iapply Hfn $$ o
    iintro o
    wp_auto
    wp_for_post
    iframe
    iexists (n + W64 1), f
    rw [show sint.Z (n + W64 1) = 1 by word, show decide ((1 : Int) = 1) = true from rfl]
    iframe
    ipureintro; decide
  have hn : sint.Z n = 1 := by omega
  rw [hn, show decide ((1 : Int) = 1) = true from rfl]
  have hlen : sd.length = (sint.Z seed.len).toNat := by simpa [ofU8] using Hsl.1
  by_cases h48 : seed.len = W64 48
  swap
  · simp only [h48, decide_false, Bool.not_false]
    wp_auto
    have hne : sd.length ≠ 48 := fun h => h48 (by
      have h1 : sint.Z seed.len = 48 := by have := Hsl.2; omega
      simp only [sint.Z] at h1
      apply BitVec.eq_of_toInt_eq; rw [h1]; rfl)
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  have hsd : sd.length = 48 := by rw [hlen, h48]; rfl
  simp only [h48, _root_.decide_true, Bool.not_true, hsd]
  wp_auto
  ihave %Hw := ownSlice_wf $$ Hseed
  have hcap : (48 : Int) ≤ sint.Z seed.cap := by rw [h48] at Hw; exact Hw.2
  have hb1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 16) ∧
      sint.Z (W64 16) ≤ sint.Z seed.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 16) = 16 from rfl]; omega⟩
  have hb2 : 0 ≤ sint.Z (W64 16) ∧ sint.Z (W64 16) ≤ sint.Z (W64 32) ∧
      sint.Z (W64 32) ≤ sint.Z seed.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 32) = 32 from rfl]; omega⟩
  have hb3 : 0 ≤ sint.Z (W64 32) ∧ sint.Z (W64 32) ≤ sint.Z (W64 48) ∧
      sint.Z (W64 48) ≤ sint.Z seed.cap := ⟨by decide, by decide, by
        rw [show sint.Z (W64 48) = 48 from rfl]; omega⟩
  icases (privateKey_fields K T C _ _ _).1 $$ sk with
    ⟨Hsks, Hskp, Hpub, Hst, Hleaf, Hcache, Honce, Hleaves, %Hnn⟩
  icases (publicKey_fields K _ _ _).1 $$ Hpub with ⟨Hpks, Hslr, Hsfr, %Hpn⟩
  have hz : (zeroValDef : node) = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  have hzp : (zeroValDef : PublicKey).pkSeed' = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  have hzl : ((List.replicate 16 (W8 0)) : List w8).length = 16 := by simp
  rw [hz, hzp]
  simp only [hb1, _root_.and_self, ↓reduceIte]
  wp_auto
  wp_apply wpModeSeedBoth K C seed sd dq hsd $$ [Hseed] as Hseed
  · iframe
  simp only [hb2, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl seed sd dq (W64 16) (W64 32) 16 rfl rfl (by omega)
    $$ [Hskp Hseed] as %r2 ⟨Hskp, Hseed⟩
  · iframe
  simp only [hb3, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl seed sd dq (W64 32) (W64 48) 32 rfl rfl (by omega)
    $$ [Hpks Hseed] as %r3 ⟨Hpks, Hseed⟩
  · iframe
  wp_apply wpNewLeafSecret K T C _ _ _ st _ hv $$ [Hsks Hst] as ⟨Hsks, Hst⟩
  · iframe
  simp only [ModeStatelessOnly, ModeStatefulOnly]
  wp_auto
  have hl16 : ∀ k, k ≤ 32 → (BtcLean.Shrincs.slice sd k (k + 16)).length = 16 := fun k hk => by
    simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop]; omega
  wp_apply wpCacheablePtr T tree_ptr st _ $$ [tree] as tree
  · iframe
  by_cases hzD : st.Depth' = W8 0
  case' pos =>
    have hok : ¬ (st.Shape' = W8 1 ∧ 30 < st.Depth'.toNat) := by simp [hzD]
    rw [_root_.decide_eq_true hzD, Bool.not_true]
    wp_auto
    wp_apply wpNewHasher K H.sha H.generic M _ (BtcLean.Shrincs.slice sd 32 (32 + 16)) _
      $$ [Hpkg Hpks] as %t ⟨Hpks, Hr⟩
    · iframe
    have hrange : FxmssNodeInRange st (W64 0 : w64).toNat 255 :=
      ⟨by simp, le_rfl, fun _ => by simp, fun _ => by simp⟩
    wp_apply wpFxmssNode H M HP PL T t (BtcLean.Shrincs.slice sd 32 (32 + 16)) _ _ _
      (BtcLean.Shrincs.slice sd 0 16) _ st _ (prescribedTree st) _ (W64 0) (W8 0) hv
      (hl16 0 (by decide)) (hl16 32 le_rfl) hrange rfl (by simp [prescribedTree])
      $$ [Hr Hpks Hleaf Hst] as ⟨Hr, Hpks, Hleaf, Hst⟩
    · iframe; iframe Hstarts Hends
    wp_auto
    let cache := (null : Loc)
    ihave Hstored : iprop(if st.Depth' = W8 0 then ⌜cache = null⌝ else
      ⌜cache ≠ null⌝ ∗ ownCache st (BtcLean.Shrincs.slice sd 0 16)
        (BtcLean.Shrincs.slice sd 32 48) cache) $$ []
    · rw [ite_eq_left hzD]; ipureintro; rfl
  case' neg =>
    rw [_root_.decide_eq_false hzD, Bool.not_false]
    wp_auto
    wp_apply wpNewNodeCache H M HP PL T CC (BtcLean.Shrincs.slice sd 32 (32 + 16)) _ _ _
      (BtcLean.Shrincs.slice sd 0 16) _ st _ _ eU heU hv hzD
      (hl16 0 (by decide)) (hl16 32 le_rfl) $$ [Hpks Hleaf Hst]
      as %cache ⟨Hpks, Hleaf, Hst, Hfresh⟩
    · iframe; iframe Hstarts Hends HeU
    by_cases hok : st.Shape' = W8 1 ∧ 30 < st.Depth'.toNat
    · cases eU
      swap
      · exact False.elim (heU rfl)
      simp only [hok, ne_eq, not_true_eq_false, _root_.and_self, ↓reduceIte]
      wp_auto
      iapply HΦ
      iframe
      ipureintro; exact ⟨rfl, rfl⟩
    simp only [hok, ↓reduceIte]
    wp_auto
    unfold freshCache
    icases Hfresh with ⟨%nc, Hnc, %he, Hmaps⟩
    icases (nodeCache_fields K CC _ _).1 $$ Hnc with ⟨Hmu, Hroot, Hfixed, Hbal, %Hn⟩
    wp_auto
    rw [he.2]
    ihave Hstored : iprop(if st.Depth' = W8 0 then ⌜cache = null⌝ else
      ⌜cache ≠ null⌝ ∗ ownCache st (BtcLean.Shrincs.slice sd 0 16)
        (BtcLean.Shrincs.slice sd 32 48) cache) $$ [Hmu Hroot Hfixed Hbal Hmaps]
    · rw [ite_eq_right hzD]
      isplitr
      · ipureintro; exact Hn
      unfold ownCache
      iexists nc
      iframe Hmaps
      isplitl
      · iapply (nodeCache_fields K CC cache nc).2
        rw [he.2]
        iframe; ipureintro; exact Hn
      ipureintro; exact he.1
  all_goals
    wp_apply wpTopLayerLeaves H HP PL O sk_ptr (BtcLean.Shrincs.slice sd 0 16)
      (BtcLean.Shrincs.slice sd 32 (32 + 16)) (DFrac.own 1) zeroValDef slice.nil
      (hl16 0 (by decide)) (hl16 32 le_rfl) $$ [Hsks Hpks Honce Hleaves]
      as %xs %done ⟨Hsks, Hpks, Honce, Hleaves, %hd, Hxs⟩
    · iframe; iframe Hstarts Hends
      unfold topCache
      ileft; ipureintro; exact ⟨rfl, rfl, rfl⟩
    wp_apply wpSlRoot H M HC _ (BtcLean.Shrincs.slice sd 32 (32 + 16))
      (BtcLean.Shrincs.slice sd 0 16) _ xs _ $$ [Hpks Hxs] as ⟨Hpks, Hxs⟩
    · iframe
    obtain ⟨seckey, pubkey, hk, hpriv⟩ := shrincsKeygen_valid sd hsd st hv
    simp only [hk, hok, ne_eq, not_true_eq_false, ↓reduceIte, Nat.reduceAdd]
    have hp := publicKey_fields (GF := GF) K (structFieldRef PrivateKey go!"pub" sk_ptr)
      (publicKeyOf (BtcLean.Shrincs.slice sd 32 48)
        (BtcLean.Shrincs.xmssNode (BtcLean.Shrincs.slice sd 0 16) 0 9
          (BtcLean.Shrincs.slice sd 32 48) 4 0)
        (BtcLean.Shrincs.fxmssNode (BtcLean.Shrincs.slice sd 0 16) 0 255
          (BtcLean.Shrincs.slice sd 32 48) (decide (st.Shape' = W8 1)) st.Depth'.toNat))
      (DFrac.own 1)
    simp only [publicKeyOf] at hp
    ihave Hpub := hp.2 $$ [Hpks Hslr Hsfr]
    · iframe; ipureintro; exact Hpn
    have hq := privateKey_fields (GF := GF) K T C sk_ptr
      { privateKeyOf seckey pubkey st done xs with cache' := cache } (DFrac.own 1)
    rw [hpriv] at hq
    simp only [privateKeyMk] at hq
    ihave Hsk := hq.2 $$ [Hsks Hskp Hpub Hst Hleaf Hcache Honce Hleaves]
    · iframe; ipureintro; exact Hnn
    iapply HΦ
    iframe Hseed Ho
    isplitr
    · ipureintro; rfl
    iexists done, xs, cache
    isplit
    · ipureintro; exact hd
    rw [hpriv]
    iframe Hstored
    iframe
    unfold topCache
    iright
    iframe
    ipureintro; exact hd

/-- With the cache option, Go checks seed length before cache support. On
success the key has the specification bytes and any nonempty tree has a cache. -/
theorem wpGenerateKeyCached (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (T : TreeCode) (C : KeyCode) (G : GenerateCode) (HP : SliceToNodePtrContract (GF := GF))
    (PL : ParLeavesContract (GF := GF) marshaledSha256) (O : OnceContract (GF := GF))
    (HC : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty))
    (seed : GoSlice) (sd : List UInt8) (dq : DFrac) (st : Structure) (hv : validStructure st)
    (CC : CacheCode) (opts : GoSlice) (f : GoFunc) (dop : DFrac)
    (eSeed eU : GoInterface) (heU : eU ≠ interface.nil) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗ seed ↦*{dq} ofU8 sd ∗
        globalAddr ErrInvalidSeedSize ↦□ eSeed ∗ globalAddr ErrNodeCacheUnsupported ↦□ eU ∗
        opts ↦*{dop} [f] ∗ cacheOptionFn f : IProp GF) }}
      (App (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #(prescribedTree st)))
        (Val #opts))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); seed ↦*{dq} ofU8 sd ∗
        opts ↦*{dop} [f] ∗ if sd.length ≠ 48 then ⌜l = null ∧ e = eSeed⌝ else
        if st.Shape' = W8 1 ∧ 30 < st.Depth'.toNat then ⌜l = null ∧ e = eU⌝ else
        match BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) with
        | .error _ => False
        | .ok (seckey, pubkey) => ⌜e = interface.nil⌝ ∗
            ∃ (once : sync.Once) (leaves : GoSlice) (cache : Loc),
              l ↦ { privateKeyOf seckey pubkey st once leaves with cache' := cache } ∗
              topCache once leaves (BtcLean.Shrincs.slice sd 0 16) (BtcLean.Shrincs.slice sd 32 48)
                (DFrac.own 1) ∗
              if st.Depth' = W8 0 then ⌜cache = null⌝ else
                ⌜cache ≠ null⌝ ∗ ownCache st (BtcLean.Shrincs.slice sd 0 16)
                  (BtcLean.Shrincs.slice sd 32 48) cache }} := by
  iintro %Φ Hpre HΦ
  iapply wpGenerateKeyCachedReady H M T C G HP PL O HC seed sd dq st hv CC opts f dop
    eSeed eU heU $$ Hpre
  inext
  iintro %l %e ⟨Hseed, Ho, Hout⟩
  iapply HΦ
  iframe Hseed Ho
  by_cases hs : sd.length ≠ 48
  · simp only [ite_eq_left hs]; iexact Hout
  simp only [ite_eq_right hs]
  by_cases hu : st.Shape' = W8 1 ∧ 30 < st.Depth'.toNat
  · simp only [ite_eq_left hu]; iexact Hout
  simp only [ite_eq_right hu]
  cases hk : BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) with
  | error _ => iexact Hout
  | ok keys =>
    rcases keys with ⟨sec, pub⟩
    icases Hout with ⟨He, %once, %leaves, %cache, -, Hsk, Htop, Hcache⟩
    simp only
    iframe He
    iexists once, leaves, cache
    iframe

/-- The public cache-enabled call uses the proved worker pool, once-only
initialization and SHA-256 marshaling operations. -/
theorem wpGenerateKeyCached_of (K : ShrincsCode) (KS : Sha256Code)
    (E : GenericSha256Executed) (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (M : Sha256MarshalCode)
    (T : TreeCode) (C : KeyCode) (G : GenerateCode) (HP : SliceToNodePtrContract (GF := GF))
    (MP : MaxProcsContract (GF := GF))
    (HC : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty))
    (seed : GoSlice) (sd : List UInt8) (dq : DFrac) (st : Structure) (hv : validStructure st)
    (CC : CacheCode) (opts : GoSlice) (f : GoFunc) (dop : DFrac)
    (eSeed eU : GoInterface) (heU : eU ≠ interface.nil) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗ seed ↦*{dq} ofU8 sd ∗
        globalAddr ErrInvalidSeedSize ↦□ eSeed ∗ globalAddr ErrNodeCacheUnsupported ↦□ eU ∗
        opts ↦*{dop} [f] ∗ cacheOptionFn f : IProp GF) }}
      (App (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #(prescribedTree st)))
        (Val #opts))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); seed ↦*{dq} ofU8 sd ∗
        opts ↦*{dop} [f] ∗ if sd.length ≠ 48 then ⌜l = null ∧ e = eSeed⌝ else
        if st.Shape' = W8 1 ∧ 30 < st.Depth'.toNat then ⌜l = null ∧ e = eU⌝ else
        match BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) with
        | .error _ => False
        | .ok (seckey, pubkey) => ⌜e = interface.nil⌝ ∗
            ∃ (once : sync.Once) (leaves : GoSlice) (cache : Loc),
              ⌜once.done'.v' ≠ W32 0⌝ ∗
              l ↦ { privateKeyOf seckey pubkey st once leaves with cache' := cache } ∗
              topCache once leaves (BtcLean.Shrincs.slice sd 0 16) (BtcLean.Shrincs.slice sd 32 48)
                (DFrac.own 1) ∗
              if st.Depth' = W8 0 then ⌜cache = null⌝ else
                ⌜cache ≠ null⌝ ∗ ownCache st (BtcLean.Shrincs.slice sd 0 16)
                  (BtcLean.Shrincs.slice sd 32 48) cache }} := by
  have H : HasherHyps (GF := GF) marshaledSha256 :=
    ⟨K, KS, E, hR, unmarshalContract_of M KS, appendContract_of M KS⟩
  exact wpGenerateKeyCachedReady H M T C G HP (wpParLeaves H M MP) wpOnce HC seed sd dq st hv
    CC opts f dop eSeed eU heU

end
end ShrincsGo
end Perennial
