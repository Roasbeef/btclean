import Shrincs.Keys
import Shrincs.Sign
import Shrincs.SignStatefulCached

/-!
  # Signing with an installed node cache

  An asynchronous prefetch may keep reading the key's seeds. The caller
  shares immutable key fields and owns the mutable cache across calls.

  Checked claims:
  * `wpSignCachedSplit` preserves the cache and access to the top layer.
  * `wpSignCachedCold` starts with an installed node cache and a fresh Once.
  * `wpSignCached_parsed` relates the first cached call to the parsed key bytes.
  * `wpSignCached` signs with a previously initialized top layer.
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

/-- Signing with shared seeds and separately owned top-layer fields returns
the specified bytes or Go error and preserves access to both caches. -/
theorem wpSignCachedSplit (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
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
    (cache : Loc) (dt : DFrac) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦*□ ofU8 m ∗ ctx ↦*□ ofU8 c ∗
        signingRep sk (signingKey skSeed skPrf pkSeed slRoot sfRoot st once leaves cache)
          DFrac.discard dt ∗
        topCache once leaves skSeed pkSeed dt ∗
        ownCache st skSeed pkSeed cache ∗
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
        (∃ done xs, signingRep sk (signingKey skSeed skPrf pkSeed slRoot sfRoot st done xs cache)
          DFrac.discard dt ∗
          topCache done xs skSeed pkSeed dt) ∗
        ownCache st skSeed pkSeed cache ∗
        signResult st m c
          (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++ sfRoot)
          slRoot sfRoot (applyOpts (ps.map Prod.snd))
          s' e eCtx eG eSf eSl }} := by
  have PL := wpParLeaves H M MP
  exact wpSignCore H M HS HP PL wpOnce T C HE P HM hoff msg ctx m c DFrac.discard dt
    DFrac.valid_discard sk skSeed skPrf pkSeed slRoot sfRoot st h0 h1 h2 h3 h4 hv opts ps dop
    once leaves eCtx eG eSf eSl heG cache (ownCache st skSeed pkSeed cache)
    (fun index height hin hbal =>
      wpSignStatefulCached_res H M HP PL T C CC P HM hoff msg ctx m c cache sk
        skSeed skPrf pkSeed slRoot sfRoot st once leaves dt h0 h3 h2 index height eG heG
          hv hin hbal)

/-- A freshly parsed key with an installed node cache can sign before any
stateless call has computed its top layer. The returned ownership supports
further calls to `wpSignCachedSplit`. -/
theorem wpSignCachedCold (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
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
    (eCtx eG eSf eSl : GoInterface) (heG : eG ≠ interface.nil)
    (cache : Loc) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦*□ ofU8 m ∗ ctx ↦*□ ofU8 c ∗
        sk ↦ signingKey skSeed skPrf pkSeed slRoot sfRoot st zeroValDef slice.nil cache ∗
        ownCache st skSeed pkSeed cache ∗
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
        (∃ done xs, signingRep sk (signingKey skSeed skPrf pkSeed slRoot sfRoot st done xs cache)
          DFrac.discard (DFrac.own 1) ∗
          topCache done xs skSeed pkSeed (DFrac.own 1)) ∗
        ownCache st skSeed pkSeed cache ∗
        signResult st m c
          (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++ sfRoot)
          slRoot sfRoot (applyOpts (ps.map Prod.snd))
          s' e eCtx eG eSf eSl }} := by
  iintro %Φ ⟨#Hpkg, #Hfips, #Hs, #He, Hm, Hc, Hsk, HR, Ho, #Hps, #Hz,
    #Hsf, #Hsl, #Hec, #Hg⟩ HΦ
  imod signingRep_share H.code T C sk _ $$ Hsk with Hsk
  iapply wpSignCachedSplit H M HS HP MP CC T C HE P HM hoff msg ctx m c sk
    skSeed skPrf pkSeed slRoot sfRoot st h0 h1 h2 h3 h4 hv opts ps dop
    zeroValDef slice.nil eCtx eG eSf eSl heG cache (DFrac.own 1) $$ [Hm Hc Hsk HR Ho]
  · iframe; iframe Hpkg Hfips Hs He Hps Hz Hsf Hsl Hec Hg
    unfold topCache
    ileft
    ipureintro; exact ⟨rfl, rfl, rfl⟩
  iexact HΦ

/-- A key with a previously initialized top layer can sign with all key
fields shared read-only. -/
theorem wpSignCached (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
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
        ownCache st skSeed pkSeed cache ∗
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
        ownCache st skSeed pkSeed cache ∗
        signResult st m c
          (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++ sfRoot)
          slRoot sfRoot (applyOpts (ps.map Prod.snd))
          s' e eCtx eG eSf eSl }} := by
  have step := wpSignCachedSplit H M HS HP MP CC T C HE P HM hoff msg ctx m c sk
    skSeed skPrf pkSeed slRoot sfRoot st h0 h1 h2 h3 h4 hv opts ps dop
    once leaves eCtx eG eSf eSl heG cache DFrac.discard
  simp only [signingRep_same] at step
  exact step

/-- Signing with the cache installed on a parsed key uses the original
82 bytes and preserves the cache and the top-layer state. -/
theorem wpSignCached_parsed (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HP : SliceToNodePtrContract (GF := GF))
    (MP : MaxProcsContract (GF := GF)) (CC : CacheCode)
    (T : TreeCode) (C : KeyCode) (HE : ArrayEqSemantics)
    (P : PrfMsgCode) (HM : HmacCode) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (sk cache : Loc)
    (bs : List UInt8) (hbs : bs.length = 82) (hv : validStructure (parsedStructure bs))
    (opts : GoSlice) (ps : List (GoFunc × (SignOpts → SignOpts))) (dop : DFrac)
    (eCtx eG eSf eSl : GoInterface) (heG : eG ≠ interface.nil) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦*□ ofU8 m ∗ ctx ↦*□ ofU8 c ∗
        sk ↦ { parsedPrivateKey bs with cache' := cache } ∗
        ownCache (parsedStructure bs) (BtcLean.Shrincs.slice bs 0 16)
          (BtcLean.Shrincs.slice bs 32 48) cache ∗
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
        (∃ done xs, signingRep sk (signingKey (BtcLean.Shrincs.slice bs 0 16)
            (BtcLean.Shrincs.slice bs 16 32) (BtcLean.Shrincs.slice bs 32 48)
            (BtcLean.Shrincs.slice bs 48 64) (BtcLean.Shrincs.slice bs 66 82)
            (parsedStructure bs) done xs cache) DFrac.discard (DFrac.own 1) ∗
          topCache done xs (BtcLean.Shrincs.slice bs 0 16) (BtcLean.Shrincs.slice bs 32 48)
            (DFrac.own 1)) ∗
        ownCache (parsedStructure bs) (BtcLean.Shrincs.slice bs 0 16)
          (BtcLean.Shrincs.slice bs 32 48) cache ∗
        signResult (parsedStructure bs) m c bs (BtcLean.Shrincs.slice bs 48 64)
          (BtcLean.Shrincs.slice bs 66 82) (applyOpts (ps.map Prod.snd))
          s' e eCtx eG eSf eSl }} := by
  obtain ⟨h0, h1, h2, h3, h4, hkey, hsplit⟩ := parsedPrivateKey_wellFormed bs hbs
  have H : HasherHyps (GF := GF) marshaledSha256 :=
    ⟨K, KS, E, hR, unmarshalContract_of M KS, appendContract_of M KS⟩
  have hs := wpSignCachedCold H M HS HP MP CC T C HE P HM hoff msg ctx m c sk
    _ _ _ _ _ (parsedStructure bs) h0 h1 h2 h3 h4 hv opts ps dop eCtx eG eSf eSl heG cache
  rw [hsplit] at hs
  rw [hkey]
  exact hs

end
end ShrincsGo
end Perennial
