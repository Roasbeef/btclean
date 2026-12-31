import Shrincs.Sign
import Shrincs.NodeCacheShared

/-!
  # Shared signing with an initialized top layer and node cache

  The immutable key and its top-layer leaves can be read simultaneously.
  The node-cache mutex serializes authentication-path updates. Each call
  takes its own options and retains its own signature buffer.

  Checked claims:
  - `shareCachedKey` converts an initialized key to persistent ownership.
  - `wpSignCachedShared` relates concurrent calls to the signing specification.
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

/-- Once the top layer has been initialized, any number of callers can read
the key and its leaves and use the mutex guarding the node cache. -/
theorem shareCachedKey (K : ShrincsCode) (CC : CacheCode) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice) (cache : Loc) (hd : once.done'.v' ≠ W32 0) :
    (sk ↦ signingKey skSeed skPrf pkSeed slRoot sfRoot st once leaves cache ∗
      topCache once leaves skSeed pkSeed (DFrac.own 1) ∗
      ownCache st skSeed pkSeed cache : IProp GF) ⊢
    |={⊤}=> □ (sk ↦□ signingKey skSeed skPrf pkSeed slRoot sfRoot st once leaves cache ∗
      topCache once leaves skSeed pkSeed DFrac.discard ∗
      □ sharedCache st skSeed pkSeed cache) := by
  iintro ⟨Hsk, Htop, Hcache⟩
  unfold topCache
  icases Htop with (%hzero | ⟨-, Hxs⟩)
  · exact False.elim (hd (by rw [hzero.1]; rfl))
  ipersist Hsk
  imod ownSlice_persist $$ Hxs with #Hxs
  imod shareNodeCache K CC st skSeed pkSeed cache $$ Hcache with #Hcache
  imodintro
  imodintro
  iframe Hsk
  isplit
  · iright
    iframe Hxs
    ipureintro; exact hd
  imodintro
  iexact Hcache

/-- Calls to Sign sharing one initialized key and node cache return the
specified signature bytes or the corresponding Go error. -/
theorem wpSignCachedShared (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HP : SliceToNodePtrContract (GF := GF))
    (MP : MaxProcsContract (GF := GF)) (CC : CacheCode)
    (T : TreeCode) (C : KeyCode) (HE : ArrayEqSemantics)
    (P : PrfMsgCode) (HM : HmacCode) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (h0 : skSeed.length = 16) (h1 : skPrf.length = 16) (h2 : pkSeed.length = 16)
    (h3 : slRoot.length = 16) (h4 : sfRoot.length = 16)
    (hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32))
    (opts : GoSlice) (ps : List (GoFunc × (SignOpts → SignOpts))) (dop : DFrac)
    (once : sync.Once) (leaves : GoSlice) (eCtx eG eSf eSl : GoInterface) (heG : eG ≠ interface.nil)
    (cache : Loc) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦*□ ofU8 m ∗ ctx ↦*□ ofU8 c ∗
        sk ↦□ signingKey skSeed skPrf pkSeed slRoot sfRoot st once leaves cache ∗
        topCache once leaves skSeed pkSeed DFrac.discard ∗
        □ sharedCache st skSeed pkSeed cache ∗
        opts ↦*{dop} ps.map Prod.fst ∗ ([∗list] p ∈ ps, signOptionFn p.1 p.2) ∗
        globalAddr disabledRoot ↦□ (array.mk 16 (ofU8 disabledBytes) : node) ∗
        globalAddr ErrStatefulDisabled ↦□ eSf ∗ globalAddr ErrStatelessDisabled ↦□ eSl ∗
        globalAddr ErrContextTooLong ↦□ eCtx ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Sign"))
        (Val #msg)) (Val #ctx)) (Val #opts))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        msg ↦*□ ofU8 m ∗ ctx ↦*□ ofU8 c ∗
        opts ↦*{dop} ps.map Prod.fst ∗
        (∃ done xs, sk ↦□ signingKey skSeed skPrf pkSeed slRoot sfRoot st done xs cache ∗
          topCache done xs skSeed pkSeed DFrac.discard) ∗
        □ sharedCache st skSeed pkSeed cache ∗
        signResult st m c
          (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++ sfRoot)
          slRoot sfRoot (applyOpts (ps.map Prod.snd))
          s' e eCtx eG eSf eSl }} := by
  have PL := wpParLeaves H M MP
  have step := wpSignCore H M HS HP PL wpOnce T C HE P HM hoff msg ctx m c DFrac.discard
    DFrac.discard DFrac.valid_discard sk skSeed skPrf pkSeed slRoot sfRoot st h0 h1 h2 h3 h4 hv
    opts ps dop once leaves eCtx eG eSf eSl heG cache iprop(□ sharedCache st skSeed pkSeed cache)
  simp only [signingRep_same] at step
  apply step
  intro index height hin hbal res hres
  have state := wpSignStatefulWithPath H M HP PL T C P HM hoff msg ctx m c DFrac.discard
    DFrac.valid_discard sk skSeed skPrf pkSeed slRoot sfRoot st once leaves h0 h3 h2
    index height eG heG hv hin DFrac.discard cache iprop(□ sharedCache st skSeed pkSeed cache)
  simp only [signingRep_same, hres] at state
  apply state
  intro _ sig bs pk ls tp
  have hd : (W8 255 - height).toNat = 255 - height.toNat := by
    rw [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl]
    have := height.isLt; omega
  have hi : FxmssNodeInRange st index.toNat (255 - (W8 255 - height).toNat) := by
    rw [hd, Nat.sub_sub_self (by have := height.isLt; omega)]
    exact hin
  iintro %Φ ⟨#Hpkg, #Hstarts, #Hends, Hs, Hcap, #Hpk, #Hls, #Htr, Hcache⟩ HΦ
  wp_apply wpNodeCacheAuthPathShared H M HP MP T CC cache pkSeed sig bs pk ls skSeed tp st
    ⟨index, W8 255 - height⟩ hv h0 h2 hi (fun h => BitVec.eq_of_toNat_eq (hd.trans (hbal h)))
    $$ [Hs Hcap Hcache] as %out ⟨Hcache, Hs, Hcap⟩
  · iframe Hstarts Hends Hpk Hls Htr; iframe
  iapply HΦ
  iframe Hpk Hls Htr; iframe

end
end ShrincsGo
end Perennial
