import Shrincs.Keys

/-!
  # Generate, sign, verify: the composed triple

  `wpVerify_of`, `wpGenerateKey_of` and `wpSign_of` each describe one exported
  function. This module composes them, with `wpPubKey` for the public key and
  `shrincsVerify_goSign` for the spec's correctness, into one statement about
  the Go calls a user makes in order: `sk, _ := GenerateKey(seed, s)`, then
  `sig, err := sk.Sign(msg, ctx, opts...)`, then
  `Verify(msg, sig, ctx, sk.PubKey())`.

  The statement composes the triples in the logic rather than as one Goose
  program: its conclusion is a weakest precondition of the `GenerateKey`
  call whose postcondition is a weakest precondition of the `Sign` call,
  and so on, so the postcondition of each call is what the next one starts
  from. Each call is the Goose expression the earlier triples are stated on.

  Checked claims:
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
variable [sem : go.Semantics]

/-- **A signature btcd makes under a key it generated is one its verifier
accepts.** Take a 48-byte seed `sd`, a valid structure `st` (shape 0, or shape
1 with depth at most 64), a message `m`, a context `c` of at most 255 bytes,
and option functions `ps` with models. Then `GenerateKey(seed, st)` returns a
key `sk` with a nil error; `sk.Sign(msg, ctx, opts...)` returns a signature
`sig` and an error `e`; and if `e` is nil, `sk.PubKey()` returns a key `pk`
for which `Verify(msg, sig, ctx, pk)` returns `true`.

The hypotheses are exactly the union of those of `wpGenerateKey_of`,
`wpSign_of` and `wpVerify_of`: the code assumptions `ShrincsCode`,
`Sha256Code`, `GenericSha256Executed`, `Sha256MarshalCode`, `PrfMsgCode` and
`HmacCode`; `RecordApprovedSpec`; the semantics hypotheses
`SliceU32Semantics`, `SliceToNodeContract` and `ArrayEqSemantics`;
`GodebugFips140NotOnly`; and the error-global values `eSeed`, `eS`, `eCtx`
and `eG` with `eS` and `eG` non-nil. The data hypotheses are the 48-byte seed
of `wpSign_of`, the valid structure, which replaces `wpSign_of`'s
`shrincsKeygen` success hypothesis (`shrincsKeygen_valid` derives it), and
the context bound of `shrincsVerify_goSign`. The message and context are owned
in full, so that `Sign` and `Verify` can each take them at the fraction their
triples state. -/
theorem wpGenerateSignVerify (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HC : SliceToNodeContract (GF := GF)) (HE : ArrayEqSemantics)
    (P : PrfMsgCode) (HM : HmacCode) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (seed : GoSlice) (sd : List UInt8) (hsd : sd.length = 48) (dsd : DFrac) (st : Structure)
    (hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 64))
    (msg ctx : GoSlice) (m c : List UInt8) (hc : c.length ≤ 255)
    (opts : GoSlice) (ps : List (GoFunc × (SignOpts → SignOpts))) (dop : DFrac)
    (eSeed eS eCtx eG : GoInterface) (heS : eS ≠ interface.nil) (heG : eG ≠ interface.nil) :
    (sha256Pkg ∗ fips140Pkg ∗ seed ↦*{dsd} ofU8 sd ∗ msg ↦* ofU8 m ∗ ctx ↦* ofU8 c ∗
        opts ↦*{dop} ps.map Prod.fst ∗ ([∗list] p ∈ ps, signOptionFn p.1 p.2) ∗
        globalAddr ErrInvalidSeedSize ↦□ eSeed ∗ globalAddr ErrInvalidStructure ↦□ eS ∗
        globalAddr ErrContextTooLong ↦□ eCtx ∗ globalAddr ErrGrindExhausted ↦□ eG :
        IProp GF) ⊢
      WP (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #st)) {{ v,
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
  iintro ⟨#Hpkg, #Hfips, Hseed, Hm, Hc, Ho, #Hps, #Hg1, #Hg2, #Hg3, #Hg4⟩
  obtain ⟨seckey, pubkey, hk, -⟩ := shrincsKeygen_valid sd hsd st hv
  obtain ⟨-, hpl, -⟩ := shrincsKeygen_ok sd hsd st hk
  wp_apply wpGenerateKey_of K KS E hR M HS seed sd dsd st eSeed eS heS
    $$ [Hseed] as %l %e ⟨-, Hr⟩
  · iframe
    isplitl
    · iexact Hg1
    · iexact Hg2
  simp only [hsd, not_true_eq_false, ↓reduceIte, hk]
  icases Hr with ⟨%He, Hsk⟩
  subst He
  iexists l
  isplitr
  · ipureintro; rfl
  wp_apply wpSign_of K KS E hR M HS HC P HM hoff msg ctx m c (DFrac.own 1)
    DFrac.valid_own_one l sd hsd st seckey pubkey hk opts ps dop eCtx eG heG
    $$ [Hm Hc Hsk Ho] as %s' %e ⟨Hm, Hc, Hsk, Ho, Hr⟩
  · iframe
    isplitl
    · iexact Hps
    isplitl
    · iexact Hg3
    · iexact Hg4
  iexists s', e
  isplitr
  · ipureintro; rfl
  iintro %He
  simp only [show ¬ 255 < c.length by omega, ↓reduceIte]
  rcases hx : BtcLean.Shrincs.shrincsSign m c seckey
      ((applyOpts (ps.map Prod.snd)).1.map (·.toNat)) (applyOpts (ps.map Prod.snd)).2
    with _ | x
  · simp only [hx]
    icases Hr with %Hr
    exact absurd (Hr.2 ▸ He) heG
  simp only [hx]
  icases Hr with ⟨-, Hsig, -⟩
  wp_apply wpPubKey K l (privateKeyOf seckey pubkey st) (DFrac.own 1) $$ [Hsk]
    as %pk ⟨Hpk, Hsk⟩
  · iframe
  iexists pk
  isplitr
  · ipureintro; rfl
  have h16 : ∀ k, k + 16 ≤ 48 → (BtcLean.Shrincs.slice pubkey k (k + 16)).length = 16 :=
    fun k hk => slice16_length pubkey k (by omega)
  wp_apply wpVerify_of K KS E hR M HS HC HE msg s' ctx m x c (DFrac.own 1) (DFrac.own 1)
    DFrac.valid_own_one pk (BtcLean.Shrincs.slice pubkey 0 16) (BtcLean.Shrincs.slice pubkey 16 32)
    (BtcLean.Shrincs.slice pubkey 32 48) (h16 0 (by norm_num)) (h16 16 (by norm_num))
    (h16 32 (by norm_num)) $$ [Hm Hsig Hc Hpk] as -
  · iframe
  ipureintro
  rw [shrincsVerify_goSign sd hsd st hk m c hc (applyOpts (ps.map Prod.snd)) hx]

end
end ShrincsGo
end Perennial
