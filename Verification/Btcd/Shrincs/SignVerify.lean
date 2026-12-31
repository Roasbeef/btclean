import Shrincs.Keys
import Shrincs.GenerateKey
import Shrincs.Verify
import Shrincs.Sign

/-!
  # Generate, sign, verify: the composed triple

  `wpVerify_of`, `wpGenerateKey_of` and `wpSign_of` each describe one exported
  function. This module composes them, with `wpPubKey` for the public key and
  `shrincsVerify_goSign` for the spec's correctness, into one statement about
  the Go calls a user makes in order: `sk, _ := GenerateKey(seed, tree)`, then
  `sig, err := sk.Sign(msg, ctx, opts...)`, then
  `Verify(msg, sig, ctx, sk.PubKey())`.

  The statement composes the triples in the logic rather than as one Goose
  program: its conclusion is a weakest precondition of the `GenerateKey`
  call whose postcondition is a weakest precondition of the `Sign` call,
  and so on, so the postcondition of each call is what the next one starts
  from. Each call is the Goose expression the earlier triples are stated on.

  Checked claims:
  * `wpSign_parsed` uses the original private key bytes for the signing specification.
  - `wpGenerateSignVerify`: for a 48-byte seed, a valid structure and a
    context of at most 255 bytes, `GenerateKey` returns a key with a nil
    error, and if `Sign` then returns a nil error, `Verify` on the message,
    the signature, the context and the key's `PubKey()` returns `true`.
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [sync.Assumptions]

/-- A parsed key starts with an empty top-layer cache. Signing uses the
original 82 bytes and returns the cache state for the next invocation. -/
theorem wpSign_parsed (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HP : SliceToNodePtrContract (GF := GF))
    (MP : MaxProcsContract (GF := GF))
    (T : TreeCode) (C : KeyCode) (HE : ArrayEqSemantics)
    (P : PrfMsgCode) (HM : HmacCode) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (sk : Loc)
    (bs : List UInt8) (hbs : bs.length = 82) (hv : validStructure (parsedStructure bs))
    (opts : GoSlice) (ps : List (GoFunc × (SignOpts → SignOpts))) (dop : DFrac)
    (eCtx eG eSf eSl : GoInterface) (heG : eG ≠ interface.nil) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦* ofU8 m ∗ ctx ↦* ofU8 c ∗
        sk ↦ parsedPrivateKey bs ∗
        opts ↦*{dop} ps.map Prod.fst ∗ ([∗list] p ∈ ps, signOptionFn p.1 p.2) ∗
        globalAddr disabledRoot ↦□ (array.mk 16 (ofU8 disabledBytes) : node) ∗
        globalAddr ErrStatefulDisabled ↦□ eSf ∗ globalAddr ErrStatelessDisabled ↦□ eSl ∗
        globalAddr ErrContextTooLong ↦□ eCtx ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Sign"))
        (Val #msg)) (Val #ctx)) (Val #opts))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        msg ↦* ofU8 m ∗ ctx ↦* ofU8 c ∗
        opts ↦*{dop} ps.map Prod.fst ∗
        (∃ done xs, sk ↦ privateKeyMk (BtcLean.Shrincs.slice bs 0 16)
            (BtcLean.Shrincs.slice bs 16 32) (BtcLean.Shrincs.slice bs 32 48)
            (BtcLean.Shrincs.slice bs 48 64) (BtcLean.Shrincs.slice bs 66 82)
            (parsedStructure bs) done xs ∗
          topCache done xs (BtcLean.Shrincs.slice bs 0 16) (BtcLean.Shrincs.slice bs 32 48)
            (DFrac.own 1)) ∗
        signResult (parsedStructure bs) m c bs (BtcLean.Shrincs.slice bs 48 64)
          (BtcLean.Shrincs.slice bs 66 82) (applyOpts (ps.map Prod.snd))
          s' e eCtx eG eSf eSl }} := by
  obtain ⟨h0, h1, h2, h3, h4, hkey, hsplit⟩ := parsedPrivateKey_wellFormed bs hbs
  have H : HasherHyps (GF := GF) marshaledSha256 :=
    ⟨K, KS, E, hR, unmarshalContract_of M KS, appendContract_of M KS⟩
  have hs := wpSign H M HS HP (wpParLeaves H M MP) wpOnce T C HE P HM hoff msg ctx m c
    (DFrac.own 1) DFrac.valid_own_one sk _ _ _ _ _ (parsedStructure bs) h0 h1 h2 h3 h4 hv opts
    ps dop (zero_val sync.Once) slice.nil eCtx eG eSf eSl heG
  rw [hsplit] at hs
  rw [hkey]
  iintro %Φ ⟨#Hpkg, #Hfips, #Hs, #He, Hm, Hc, Hsk, Ho, #Hps, #Hz, #Hsf, #Hsl, #Hec, #Hg⟩ HΦ
  iapply hs $$ [Hm Hc Hsk Ho] HΦ
  iframe
  iframe Hpkg Hfips Hs He Hps Hz Hsf Hsl Hec Hg
  unfold topCache
  ileft
  ipureintro; exact ⟨rfl, rfl, rfl⟩

/-- Given a 48-byte seed, a valid prescribed tree and a context of at most
255 bytes, every successful signing call verifies under the generated key. -/
theorem wpGenerateSignVerify (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HC : SliceToNodeContract (GF := GF))
    (HP : SliceToNodePtrContract (GF := GF)) (HA : SliceToBytesContract (GF := GF) 560)
    (HB : SliceToBytesContract (GF := GF) 512) (HE : ArrayEqSemantics)
    (MP : MaxProcsContract (GF := GF)) (T : TreeCode) (C : KeyCode) (G : GenerateCode)
    (CL : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty))
    (P : PrfMsgCode) (HM : HmacCode) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (seed : GoSlice) (sd : List UInt8) (hsd : sd.length = 48) (dsd : DFrac) (st : Structure)
    (hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32))
    (msg ctx : GoSlice) (m c : List UInt8) (hc : c.length ≤ 255)
    (opts : GoSlice) (ps : List (GoFunc × (SignOpts → SignOpts))) (dop : DFrac)
    (eSeed eCtx eG eSf eSl : GoInterface) (heG : eG ≠ interface.nil)
    (heSf : eSf ≠ interface.nil) (heSl : eSl ≠ interface.nil) :
    (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        seed ↦*{dsd} ofU8 sd ∗ msg ↦* ofU8 m ∗ ctx ↦* ofU8 c ∗
        opts ↦*{dop} ps.map Prod.fst ∗ ([∗list] p ∈ ps, signOptionFn p.1 p.2) ∗
        globalAddr ErrInvalidSeedSize ↦□ eSeed ∗ globalAddr disabledRoot ↦□
          (array.mk 16 (ofU8 disabledBytes) : node) ∗
        globalAddr ErrStatefulDisabled ↦□ eSf ∗ globalAddr ErrStatelessDisabled ↦□ eSl ∗
        globalAddr ErrContextTooLong ↦□ eCtx ∗ globalAddr ErrGrindExhausted ↦□ eG :
        IProp GF) ⊢
      WP (App (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #(prescribedTree st)))
          (Val #slice.nil)) {{ v,
        ∃ sk : Loc, ⌜v = PairV #sk #interface.nil⌝ ∗
        WP (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Sign"))
            (Val #msg)) (Val #ctx)) (Val #opts)) {{ w,
          ∃ (sig : GoSlice) (e : GoInterface), ⌜w = PairV #sig #e⌝ ∗
          (⌜e = interface.nil⌝ -∗
            WP (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"PubKey"))
                (Val #())) {{ p,
              ∃ pk : Loc, ⌜p = #pk⌝ ∗
              WP (App (App (App (App (Val (@! Verify)) (Val #msg)) (Val #sig)) (Val #ctx))
                  (Val #pk)) {{ r, ⌜r = #true⌝ }} }}) }} }} := by
  iintro ⟨#Hpkg, #Hfips, #Hstart, #Hend, Hseed, Hm, Hc, Ho, #Hps, #Hg1, #Hz, #Hsf, #Hsl,
    #Hg3, #Hg4⟩
  obtain ⟨seckey, pubkey, hk, -⟩ := shrincsKeygen_valid sd hsd st hv
  obtain ⟨-, hpl, -⟩ := shrincsKeygen_ok sd hsd st hk
  wp_apply wpGenerateKey_of K KS E hR M T C G HP MP CL seed sd dsd st hv eSeed
    $$ [Hseed] as %l %e ⟨-, Hr⟩
  · iframe; iframe Hstart Hend Hg1
  simp only [hsd, not_true_eq_false, ↓reduceIte, hk]
  icases Hr with ⟨%He, %once, %leaves, -, Hsk, Htop⟩
  subst He
  iexists l
  isplitr
  · ipureintro; rfl
  wp_apply wpSign_of K KS E hR M HS HP MP T C HE P HM hoff msg ctx m c (DFrac.own 1)
    DFrac.valid_own_one l sd hsd st seckey pubkey hk opts ps dop once leaves eCtx eG eSf eSl heG
    $$ [Hm Hc Hsk Htop Ho] as %s' %e ⟨Hm, Hc, -, ⟨%done, %xs, Hsk, -⟩, Hr⟩
  · iframe; iframe Hstart Hend Hps Hz Hsf Hsl Hg3 Hg4
  iexists s', e
  isplitr
  · ipureintro; rfl
  iintro %He
  unfold signResult
  simp only [show ¬ 255 < c.length by omega, ↓reduceIte]
  by_cases hf : ((applyOpts (ps.map Prod.snd)).1.isSome &&
      (BtcLean.Shrincs.slice pubkey 32 48 == disabledBytes)) = true
  · simp only [hf, ↓reduceIte]
    icases Hr with %Hr
    exact absurd (Hr.2 ▸ He) heSf
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  by_cases hl : ((BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [st.Shape', st.Depth'])
      ((applyOpts (ps.map Prod.snd)).1.map (·.toNat))).isNone &&
      (BtcLean.Shrincs.slice pubkey 16 32 == disabledBytes)) = true
  · simp only [hl, ↓reduceIte]
    icases Hr with %Hr
    exact absurd (Hr.2 ▸ He) heSl
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  rcases hx : BtcLean.Shrincs.shrincsSign m c seckey
      ((applyOpts (ps.map Prod.snd)).1.map (·.toNat)) (applyOpts (ps.map Prod.snd)).2
    with _ | x
  · simp only [hx]
    icases Hr with %Hr
    exact absurd (Hr.2 ▸ He) heG
  simp only [hx]
  icases Hr with ⟨-, Hsig, -⟩
  wp_apply wpPubKey K T C l (privateKeyOf seckey pubkey st done xs) (DFrac.own 1) $$ [Hsk]
    as %pk ⟨Hpk, Hsk⟩
  · iframe
  iexists pk
  isplitr
  · ipureintro; rfl
  have h16 : ∀ k, k + 16 ≤ 48 → (BtcLean.Shrincs.slice pubkey k (k + 16)).length = 16 :=
    fun k hk => slice16_length pubkey k (by omega)
  wp_apply wpVerify_of K KS E hR M HS HC HP HA HB HE msg s' ctx m x c (DFrac.own 1) (DFrac.own 1)
    DFrac.valid_own_one pk (BtcLean.Shrincs.slice pubkey 0 16) (BtcLean.Shrincs.slice pubkey 16 32)
    (BtcLean.Shrincs.slice pubkey 32 48) (h16 0 (by norm_num)) (h16 16 (by norm_num))
    (h16 32 (by norm_num)) $$ [Hm Hsig Hc Hpk] as -
  · iframe; iframe Hend
  ipureintro
  rw [shrincsVerify_goSign sd hsd st hk m c hc (applyOpts (ps.map Prod.snd)) hx]

end
end ShrincsGo
end Perennial
