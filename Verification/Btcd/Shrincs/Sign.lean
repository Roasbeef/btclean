import Shrincs.SignStateful
import Shrincs.LeafSelect

/-!
  # Signing: `Sign`

  `sk.Sign(msg, ctx, opts...)` returns `ErrContextTooLong` for a context over
  255 bytes, runs each option on a zeroed `signOptions`, asks `leafSelect`
  for a leaf when the options set a state counter, and calls `signStateful`
  at a selected leaf and `signStateless` with the options' randomness
  otherwise. This module proves it returns the spec's `shrincsSign`.

  An option is a Go closure. The triple describes each by a model, a function
  on the pair `(counter, randomness)` (`SignOpts`), and `signOptionFn f g`
  says that calling `f` on a `signOptions` describing `s` leaves one
  describing `g s`. `WithStateCounter(c)` has the model `setCtr c` and
  `WithAuxRand(r)` the model `setAux r`; the options passed to `Sign` give
  `applyOpts`, their models applied in order. The spec's `stateCtr` is the
  counter's value as a natural number and its `optRand` is the randomness.

  Go's `Sign` does not validate the key's structure, so the triple requires
  it to be valid (shape 0, or shape 1 with depth at most 32), as
  `GenerateKey` and `ParsePrivateKey` establish. The context check is Go's
  own: the spec has none.

  Checked claims:
  - `wpWithStateCounter`, `wpWithAuxRand`: the option constructors return
    closures with the models `setCtr` and `setAux`.
  - `leafSelect_inRange`: a leaf the spec selects for a valid structure is
    in `FxmssNodeInRange`.
  - `shrincsSign_eq`: `shrincsSign` on a key laid out from 16-byte fields is
    the stateless signature or `statefulSign`, as the leaf selection says.
  - `shrincsKeygen_ok`: the layout of a key the spec's `shrincsKeygen`
    returns.
  - `wpLeafSelectPtr`: `leafSelect` through a pointer.
  - `wpSign`: `Sign` returns `shrincsSign` with the options' counter and
    randomness, or `ErrContextTooLong` for a long context.
  - `wpSign_of`: the same for a key from `GenerateKey`, with
    `UnmarshalContract` discharged.
  - `shrincsVerify_goSign`: the spec's `shrincsVerify` accepts the signature
    `wpSign_of` describes, under the public key of a key from `GenerateKey`.
    It is a statement about the spec's values only.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The options `Sign` collects: the state counter, if one was given, and the
auxiliary randomness, if any was given. -/
abbrev SignOpts := Option w64 × Option (List UInt8)

/-- `WithStateCounter(c)` sets the state counter to `c`. -/
def setCtr (c : w64) (s : SignOpts) : SignOpts := (some c, s.2)

/-- `WithAuxRand(r)` sets the auxiliary randomness to `r`. -/
def setAux (r : List UInt8) (s : SignOpts) : SignOpts := (s.1, some r)

/-- The options a list of option models produces, applied in order from no
options. -/
def applyOpts (gs : List (SignOpts → SignOpts)) : SignOpts :=
  gs.foldl (fun s g => g s) (none, none)

/-- The bytes 0 and 1 differ. -/
theorem w8_zero_ne_one : (W8 0 : w8) ≠ W8 1 := by decide

/-- For an unbalanced structure, or a balanced one of depth at most 64, and a
counter below `2 ^ 64`, the leaf `(i, h)` the spec's `shrincsSfLeafSelect`
selects is in `FxmssNodeInRange`. -/
theorem leafSelect_inRange [GooseExts] (st : Structure) (c : Nat) (hc : c < 2 ^ 64)
    (hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 64)) {i h : Nat}
    (hs : BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [st.Shape', st.Depth']) (some c) =
      some (i, h)) :
    FxmssNodeInRange st i h := by
  have hsh : st.Shape' = W8 0 ∨ st.Shape' = W8 1 := hv.imp id And.left
  rw [leafSelect_go _ _ c hc hsh] at hs
  have hd := st.Depth'.isLt
  rcases hv with h0 | ⟨h1, hle⟩
  · simp only [maxStateCounterGo, h0, w8_zero_ne_one, ne_eq, not_false_eq_true, ↓reduceIte] at hs
    unfold FxmssNodeInRange
    rw [h0]
    by_cases hz : st.Depth' = W8 0
    · simp only [hz, ↓reduceIte] at hs; simp at hs
    simp only [hz, ↓reduceIte] at hs
    split_ifs at hs <;> cases hs <;>
      simp only [_root_.false_or, not_lt] at * <;>
      exact ⟨by omega, by omega, fun h => absurd h w8_zero_ne_one, fun _ => by omega⟩
  · simp only [maxStateCounterGo, h1, ne_eq, not_true_eq_false, ↓reduceIte] at hs
    unfold FxmssNodeInRange
    rw [h1]
    by_cases hz : st.Depth' = W8 0
    · simp only [hz, ↓reduceIte] at hs; simp at hs
    simp only [hz, ↓reduceIte] at hs
    split_ifs at hs <;> cases hs <;>
      simp only [_root_.false_or, not_lt] at * <;>
      refine ⟨by omega, by omega, fun _ => ?_, fun h => absurd rfl h⟩
    · rw [show 255 - (255 - st.Depth'.toNat) = 64 by omega]; exact hc
    · rw [show 255 - (255 - st.Depth'.toNat) = st.Depth'.toNat by omega]
      have := Nat.one_le_two_pow (n := st.Depth'.toNat)
      omega

/-- For a secret key laid out as `skSeed ‖ skPRF ‖ pkSeed ‖ slRoot ‖ shape ‖
depth ‖ sfRoot` with 16-byte fields and a structure that is unbalanced or
balanced of depth at most 32, the spec's `shrincsSign` is the stateless
signature `255 ‖ slhDsaSign (sfRoot ‖ m)` when `shrincsSfLeafSelect` selects
no leaf, and `statefulSign` at the leaf it selects otherwise. -/
theorem shrincsSign_eq [GooseExts] (m c skSeed skPrf pkSeed slRoot sfRoot : List UInt8)
    (st : Structure) (ctr : Option Nat) (aux : Option (List UInt8))
    (h0 : skSeed.length = 16) (h1 : skPrf.length = 16) (h2 : pkSeed.length = 16)
    (h3 : slRoot.length = 16) (h4 : sfRoot.length = 16)
    (hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32)) :
    BtcLean.Shrincs.shrincsSign m c
        (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++ sfRoot) ctr aux =
      match BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [st.Shape', st.Depth']) ctr with
      | none => .ok (BtcLean.Shrincs.toBytesBE 1 255 ++
          BtcLean.Shrincs.slhDsaSign (sfRoot ++ m) c skSeed skPrf pkSeed slRoot aux)
      | some (i, h) => statefulSign m c skSeed skPrf pkSeed slRoot sfRoot
          (decide (st.Shape' = W8 1)) st.Depth'.toNat i h := by
  have e1 := w8_eq_iff_toNat st.Shape' 1 (by norm_num)
  have e0 := w8_eq_iff_toNat st.Shape' 0 (by norm_num)
  simp only [Nat.cast_one, Nat.cast_zero] at e0 e1
  have hv' : st.Shape'.toNat = 0 ∨ (st.Shape'.toNat = 1 ∧ st.Depth'.toNat ≤ 32) := by
    rw [← e0, ← e1]; exact hv
  have hb : decide (st.Shape' = W8 1) = decide (st.Shape'.toNat = 1) :=
    _root_.decide_eq_decide.mpr e1
  set S := toU8 [st.Shape', st.Depth'] with hS
  have hSl : S.length = 2 := rfl
  set sk := skSeed ++ skPrf ++ pkSeed ++ slRoot ++ S ++ sfRoot with hsk
  have s0 : BtcLean.Shrincs.slice sk 0 16 = skSeed :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := []) (b := skPrf ++ pkSeed ++ slRoot ++ S ++ sfRoot)
      (by simp [hsk]) rfl (by simp [h0])
  have s1 : BtcLean.Shrincs.slice sk 16 32 = skPrf :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := skSeed) (b := pkSeed ++ slRoot ++ S ++ sfRoot)
      (by simp [hsk]) h0 (by simp [h1])
  have s2 : BtcLean.Shrincs.slice sk 32 48 = pkSeed :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := skSeed ++ skPrf) (b := slRoot ++ S ++ sfRoot)
      (by simp [hsk]) (by simp [h0, h1]) (by simp [h2])
  have s3 : BtcLean.Shrincs.slice sk 48 64 = slRoot :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := skSeed ++ skPrf ++ pkSeed) (b := S ++ sfRoot)
      (by simp [hsk]) (by simp [h0, h1, h2]) (by simp [h3])
  have s4 : BtcLean.Shrincs.slice sk 64 66 = S :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := skSeed ++ skPrf ++ pkSeed ++ slRoot)
      (b := sfRoot) (by simp [hsk]) (by simp [h0, h1, h2, h3]) (by simp [hSl])
  have s5 : BtcLean.Shrincs.slice sk 66 82 = sfRoot :=
    BtcLean.Shrincs.slice_eq_of_eq_append (a := skSeed ++ skPrf ++ pkSeed ++ slRoot ++ S)
      (b := []) (by simp [hsk]) (by simp [h0, h1, h2, h3, hSl]) (by simp [h4])
  unfold BtcLean.Shrincs.shrincsSign
  simp only [s0, s1, s2, s3, s4, s5]
  rw [hb]
  simp only [hS, toU8, List.map, UInt8.toNat_ofBitVec, BtcLean.Shrincs.fxmssShapeUnbalanced,
    BtcLean.Shrincs.fxmssShapeBalanced, BtcLean.Shrincs.bxmssMaxDepth,
    BtcLean.Shrincs.fxmssHeight]
  have n1 : ¬(st.Shape'.toNat ≠ 0 ∧ st.Shape'.toNat ≠ 1) := by omega
  have n2 : ¬(st.Shape'.toNat = 1 ∧ st.Depth'.toNat > 32) := by omega
  simp only [n1, n2, ↓reduceIte]
  rcases hsel : BtcLean.Shrincs.shrincsSfLeafSelect
    [{ toBitVec := st.Shape' }, { toBitVec := st.Depth' }] ctr with _ | ⟨i, h⟩
  · rfl
  · simp only [statefulSign, BtcLean.Shrincs.fxmssHeight]

/-- A secret key the spec's `shrincsKeygen` returns for a 48-byte seed and
the structure bytes of `st` comes from a valid structure, is laid out as
`skSeed ‖ skPRF ‖ pkSeed ‖ slRoot ‖ shape ‖ depth ‖ sfRoot` with 16-byte
fields, and the Go private key `privateKeyOf` builds from the pair holds those
fields. The public key is 48 bytes long. -/
theorem shrincsKeygen_ok [GooseExts] (sd : List UInt8) (hsd : sd.length = 48) (st : Structure)
    {seckey pubkey : List UInt8}
    (hk : BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) = .ok (seckey, pubkey)) :
    (st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32)) ∧ pubkey.length = 48 ∧
    ∃ skSeed skPrf pkSeed slRoot sfRoot : List UInt8,
      skSeed.length = 16 ∧ skPrf.length = 16 ∧ pkSeed.length = 16 ∧ slRoot.length = 16 ∧
      sfRoot.length = 16 ∧
      seckey = skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++ sfRoot ∧
      privateKeyOf seckey pubkey st = privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st := by
  have hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32) := by
    by_contra hv
    rw [shrincsKeygen_invalid sd _ _ hv] at hk
    cases hk
  obtain ⟨sec', pub', hk', hpk⟩ := shrincsKeygen_valid sd hsd st hv
  rw [hk] at hk'
  cases hk'
  have hl : ∀ a b, b ≤ 48 → (BtcLean.Shrincs.slice sd a b).length = b - a := fun a b hb =>
    BtcLean.Shrincs.slice_length (by omega)
  have l0 : (BtcLean.Shrincs.slice sd 0 16).length = 16 := hl 0 16 (by norm_num)
  have l1 : (BtcLean.Shrincs.slice sd 16 32).length = 16 := hl 16 32 (by norm_num)
  have l2 : (BtcLean.Shrincs.slice sd 32 48).length = 16 := hl 32 48 le_rfl
  have lX := BtcLean.Shrincs.xmssNode_length (BtcLean.Shrincs.slice sd 0 16) 0 9
    (BtcLean.Shrincs.slice sd 32 48) 4 0
  have lF := BtcLean.Shrincs.fxmssNode_length (BtcLean.Shrincs.slice sd 0 16) 0 255
    (BtcLean.Shrincs.slice sd 32 48) (decide (st.Shape' = W8 1)) st.Depth'.toNat
  have e1 := w8_eq_iff_toNat st.Shape' 1 (by norm_num)
  have e0 := w8_eq_iff_toNat st.Shape' 0 (by norm_num)
  simp only [Nat.cast_one, Nat.cast_zero] at e0 e1
  have hb : decide (st.Shape' = W8 1) = decide (st.Shape'.toNat = 1) :=
    _root_.decide_eq_decide.mpr e1
  have hv' : st.Shape'.toNat = 0 ∨ (st.Shape'.toNat = 1 ∧ st.Depth'.toNat ≤ 32) := by
    rw [← e0, ← e1]; exact hv
  have n1 : ¬(st.Shape'.toNat ≠ 0 ∧ st.Shape'.toNat ≠ 1) := by omega
  have n2 : ¬(st.Shape'.toNat = 1 ∧ st.Depth'.toNat > 32) := by omega
  have hk2 := hk
  simp only [BtcLean.Shrincs.shrincsKeygen, toU8, List.map, UInt8.toNat_ofBitVec,
    BtcLean.Shrincs.fxmssShapeUnbalanced, BtcLean.Shrincs.fxmssShapeBalanced,
    BtcLean.Shrincs.bxmssMaxDepth, BtcLean.Shrincs.sphxXmssHeight,
    BtcLean.Shrincs.sphxLayerCount, BtcLean.Shrincs.fxmssHeight, n1, n2, ↓reduceIte] at hk2
  obtain ⟨hsec, hpub⟩ := Prod.mk.inj (Except.ok.inj hk2)
  refine ⟨hv, ?_, _, _, _, _, _, l0, l1, l2, lX, lF, ?_, hpk⟩
  · rw [← hpub]; simp [l2, lX, BtcLean.Shrincs.fxmssNode_length]
  · rw [← hsec, hb]; rfl

/-- **The spec accepts the signature `wpSign_of` describes.** For a 48-byte
seed and a structure for which the spec's `shrincsKeygen` returns `(seckey,
pubkey)`, a context of at most 255 bytes, and any options `s`, if the value
`wpSign_of` says `Sign` returns is a
signature `x` (the spec's `shrincsSign` succeeded), then the spec's
`shrincsVerify` accepts `x` under the public key `pkSeed ‖ slRoot ‖ sfRoot`
that the Go key holds, which is the value `wpVerify_of` says `Verify` returns
on that key. -/
theorem shrincsVerify_goSign [GooseExts] (sd : List UInt8) (hsd : sd.length = 48)
    (st : Structure) {seckey pubkey : List UInt8}
    (hk : BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) = .ok (seckey, pubkey))
    (m c : List UInt8) (hc : c.length ≤ 255) (s : SignOpts) {x : List UInt8}
    (hx : BtcLean.Shrincs.shrincsSign m c seckey (s.1.map (·.toNat)) s.2 = .ok x) :
    BtcLean.Shrincs.shrincsVerify m x c (BtcLean.Shrincs.slice pubkey 0 16 ++
      BtcLean.Shrincs.slice pubkey 16 32 ++ BtcLean.Shrincs.slice pubkey 32 48) = true := by
  obtain ⟨-, hpl, -⟩ := shrincsKeygen_ok sd hsd st hk
  have hsplit : BtcLean.Shrincs.slice pubkey 0 16 ++ BtcLean.Shrincs.slice pubkey 16 32 ++
      BtcLean.Shrincs.slice pubkey 32 48 = pubkey := by
    simp only [BtcLean.Shrincs.slice, Nat.sub_zero, List.drop_zero, Nat.reduceSub]
    rw [List.take_of_length_le (l := List.drop 32 pubkey) (by simp [hpl]),
      show List.drop 32 pubkey = List.drop 16 (List.drop 16 pubkey) by simp [List.drop_drop],
      List.append_assoc, List.take_append_drop, List.take_append_drop]
  rw [hsplit]
  refine BtcLean.Shrincs.shrincsVerify_shrincsSign hsd hk hc ?_ hx
  intro n hn
  cases h : s.1 with
  | none => rw [h] at hn; cases hn
  | some w => rw [h] at hn; cases hn; exact w.isLt

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The state counter pointer `cp`: nil for `none`, and a non-nil pointer
persistently holding `c` for `some c`. -/
noncomputable def ctrRep (cp : Loc) (ctr : Option w64) : IProp GF :=
  iprop(⌜cp = null ∧ ctr = none⌝ ∨ ∃ c, ⌜cp ≠ null ∧ ctr = some c⌝ ∗ cp ↦□ c)

/-- The `signOptions` value `so` describes the options `s`: its counter
pointer by `ctrRep` and its randomness pointer by a persistent `auxRep`. -/
noncomputable def optsRep (so : signOptions) (s : SignOpts) : IProp GF :=
  iprop(ctrRep so.stateCtr' s.1 ∗ auxRep so.auxRand' s.2 DFrac.discard)

/-- The function value `f` is a `SignOption` with model `g`: called on a
pointer to a `signOptions` describing `s`, it returns, leaving the pointer at
a `signOptions` describing `g s`. -/
noncomputable def signOptionFn (f : GoFunc) (g : SignOpts → SignOpts) : IProp GF :=
  iprop(□ ∀ (o : Loc) (so : signOptions) (s : SignOpts) (Φ : val → IProp GF),
    o ↦ so -∗ optsRep so s -∗ (∀ so', o ↦ so' -∗ optsRep so' (g s) -∗ Φ #()) -∗
      WP (App (Val #f) (Val #o)) {{ Φ }})

/-- `signOptionFn` is persistent. -/
instance signOptionFn_persistent (f : GoFunc) (g : SignOpts → SignOpts) :
    Persistent (signOptionFn (GF := GF) f g) := by
  unfold signOptionFn; infer_instance

/-- `WithStateCounter(ctr)` returns a `SignOption` that sets the counter to
`ctr`. -/
theorem wpWithStateCounter (K : ShrincsCode) (ctr : w64) :
    {{ (True : IProp GF) }}
      (App (Val (@! WithStateCounter)) (Val #ctr))
    {{ (f : GoFunc), RET #f; signOptionFn f (setCtr ctr) }} := by
  have := K.WithStateCounter_unfold; have := K.signOptions_type; have := K.signOption_type
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist ctr
  imodintro
  iapply HΦ
  unfold signOptionFn
  imodintro
  iintro %o %so %s %Φ' Ho Hs HΦ'
  wp_auto
  ihave %Hn := typedPointsto_not_null _ _ _ $$ ctr
  unfold optsRep
  icases Hs with ⟨-, Ha⟩
  iapply HΦ' $$ Ho
  simp only [setCtr]
  isplitr
  · unfold ctrRep; iright; iexists ctr; isplitr
    · ipureintro; exact ⟨Hn, rfl⟩
    · iexact ctr
  · iexact Ha

/-- `WithAuxRand(r)`, for 16 bytes `r`, returns a `SignOption` that sets the
auxiliary randomness to `r`. -/
theorem wpWithAuxRand (K : ShrincsCode) (r : List UInt8) (hr : r.length = 16) :
    {{ (True : IProp GF) }}
      (App (Val (@! WithAuxRand)) (Val #(array.mk 16 (ofU8 r) : GoArray w8 16)))
    {{ (f : GoFunc), RET #f; signOptionFn f (setAux r) }} := by
  have := K.WithAuxRand_unfold; have := K.signOptions_type; have := K.signOption_type
  have := K.node_type
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist r
  imodintro
  iapply HΦ
  unfold signOptionFn
  imodintro
  iintro %o %so %s %Φ' Ho Hs HΦ'
  iapply wp_fupd
  wp_auto
  ihave %Hn := typedPointsto_not_null _ _ _ $$ aux
  ipersist aux
  imodintro
  unfold optsRep
  icases Hs with ⟨Hc, -⟩
  iapply HΦ' $$ Ho
  simp only [setAux]
  isplitl [Hc]
  · iexact Hc
  · iapply (auxRep_eq _ _ _).2; iright; iexists r; isplitr
    · ipureintro; exact ⟨Hn, rfl, hr⟩
    · iexact aux

/-- `leafSelect` called through a pointer to a structure `s` whose shape is 0
or 1 returns the spec's selection, as `wpLeafSelect` states, and gives the
points-to back. -/
theorem wpLeafSelectPtr (K : ShrincsCode) (sp : Loc) (s : Structure) (dq : DFrac) (ctr : w64)
    (hshape : s.Shape' = W8 0 ∨ s.Shape' = W8 1) :
    {{ (sp ↦{dq} s : IProp GF) }}
      (App (Val (sp @!! go.GoType.PointerType Structure.ty @!! go!"leafSelect")) (Val #ctr))
    {{ RET (PairV (PairV #(W64 ((BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [s.Shape', s.Depth'])
            (some ctr.toNat)).getD (0, 0)).1) #(W8 ((BtcLean.Shrincs.shrincsSfLeafSelect
            (toU8 [s.Shape', s.Depth']) (some ctr.toNat)).getD (0, 0)).2))
          #((BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [s.Shape', s.Depth'])
            (some ctr.toNat)).isSome)); sp ↦{dq} s }} := by
  have := K.structure_type; have := K.shape_type
  wp_start as Hs
  wp_auto
  wp_apply wpLeafSelect K s ctr hshape
  iapply HΦ; iframe

/-- **`Sign` is the spec's `shrincsSign`.** For a private key whose fields
hold the 16-byte `skSeed`, `skPRF`, `pkSeed`, `slRoot`, `sfRoot` and a valid
structure `st`, and option functions `ps` with models whose result is
`applyOpts`, `sk.Sign(msg, ctx, opts...)` returns `(nil, ErrContextTooLong)`
for a context over 255 bytes, and otherwise the spec's `shrincsSign` on the
secret key `skSeed ‖ skPRF ‖ pkSeed ‖ slRoot ‖ shape ‖ depth ‖ sfRoot` with the
options' counter and randomness: the signature with a nil error, or `(nil,
ErrGrindExhausted)` when the spec fails. Every input is given back. -/
theorem wpSign (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HC : SliceToNodeContract (GF := GF))
    (P : PrfMsgCode) (HM : HmacCode) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (dq : DFrac) (hdq : ✓ dq) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (h0 : skSeed.length = 16) (h1 : skPrf.length = 16) (h2 : pkSeed.length = 16)
    (h3 : slRoot.length = 16) (h4 : sfRoot.length = 16)
    (hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32))
    (opts : GoSlice) (ps : List (GoFunc × (SignOpts → SignOpts))) (dop : DFrac)
    (eCtx eG : GoInterface) (heG : eG ≠ interface.nil) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st ∗
        opts ↦*{dop} ps.map Prod.fst ∗ ([∗list] p ∈ ps, signOptionFn p.1 p.2) ∗
        globalAddr ErrContextTooLong ↦□ eCtx ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Sign"))
        (Val #msg)) (Val #ctx)) (Val #opts))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st ∗
        opts ↦*{dop} ps.map Prod.fst ∗
        if 255 < c.length then ⌜s' = slice.nil ∧ e = eCtx⌝ else
        match BtcLean.Shrincs.shrincsSign m c
            (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++ sfRoot)
            ((applyOpts (ps.map Prod.snd)).1.map (·.toNat)) (applyOpts (ps.map Prod.snd)).2 with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 x ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type; have := K.publicKey_type
  have := K.privateKey_type; have := K.structure_type; have := K.shape_type
  have := K.signOptions_type; have := K.signOption_type
  iintro %Φ ⟨#Hpkg, #Hfips, Hm, Hc, Hsk, Ho, #Hps, #Hec, #Hg⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  ihave %Hcl := ownSlice_len $$ Hc
  simp only [List.length_map] at Hcl
  have ecl : sint.nat ctx.len = (sint.Z ctx.len).toNat := rfl
  wp_if_destruct
  · iapply HΦ
    have hlong : 255 < c.length := by
      have : sint.Z (W64 255) = 255 := rfl
      omega
    simp only [hlong, ↓reduceIte]
    iframe
    ipureintro; simp
  have hshort : ¬ 255 < c.length := by
    have : sint.Z (W64 255) = 255 := rfl
    omega
  simp only [hshort, ↓reduceIte]
  ihave %Hol := ownSlice_len $$ Ho
  simp only [List.length_map] at Hol
  have eol : sint.nat opts.len = (sint.Z opts.len).toNat := rfl
  ihave IH : iprop(∃ (n : w64) (so : signOptions) (fv : GoFunc),
      "i" ∷ i_ptr ↦ n ∗ "opt" ∷ opt_ptr ↦ fv ∗ "o" ∷ o_ptr ↦ so ∗
      "Ho" ∷ opts ↦*{dop} ps.map Prod.fst ∗
      "Hrep" ∷ optsRep so (applyOpts ((ps.take (sint.Z n).toNat).map Prod.snd)) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z opts.len⌝) $$ [i opt o Ho]
  · iexists _, _, _
    iframe
    isplitr
    · unfold optsRep ctrRep
      isplitl
      · ileft; ipureintro; exact ⟨rfl, rfl⟩
      · iapply (auxRep_eq _ _ _).2; ileft; ipureintro; exact ⟨rfl, rfl⟩
    · ipureintro; exact ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega⟩
  wp_for IH
  wp_if_destruct
  · have hlt : sint.Z n < sint.Z opts.len := by simpa using Hif
    have hb : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z opts.len := ⟨Hn.1, hlt⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    have hk : (sint.Z n).toNat < ps.length := by omega
    obtain ⟨p, hp⟩ : ∃ p, ps[(sint.Z n).toNat]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply wp_load_slice_index opts (sint.Z n) (ps.map Prod.fst) dop p.1 Hn.1 $$ [Ho] with Ho
    · iframe; ipureintro; simp [hp]
    ihave Hf := BigSepL.bigSepL_lookup
      (Φ := fun _ (q : GoFunc × (SignOpts → SignOpts)) => signOptionFn (GF := GF) q.1 q.2) hp $$ Hps
    unfold signOptionFn
    wp_bind (App (Val #p.1) (Val #o_ptr))
    iapply Hf $$ o Hrep
    iintro %so' Ho' Hrep'
    wp_auto
    wp_for_post
    iframe
    have hn1 : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by word
    have happ : applyOpts ((ps.take ((sint.Z n).toNat + 1)).map Prod.snd) =
        p.2 (applyOpts ((ps.take (sint.Z n).toNat).map Prod.snd)) := by
      rw [List.take_add_one, hp]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, applyOpts,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    iexists n + W64 1, so', p.1
    rw [hn1, happ]
    iframe
    ipureintro; constructor <;> word
  · have hge : ¬ sint.Z n < sint.Z opts.len := by simpa using Hif
    have htk : ps.take (sint.Z n).toNat = ps := List.take_of_length_le (by omega)
    rw [htk]
    have hsh : st.Shape' = W8 0 ∨ st.Shape' = W8 1 := hv.imp id And.left
    have hbal : st.Shape' = W8 1 → st.Depth'.toNat ≤ 64 := fun h1' => by
      rcases hv with h | h
      · exact absurd (h.symm.trans h1') w8_zero_ne_one
      · exact h.2.trans (by decide)
    have hseq := shrincsSign_eq m c skSeed skPrf pkSeed slRoot sfRoot st
    rcases hA : applyOpts (ps.map Prod.snd) with ⟨A1, A2⟩
    unfold optsRep
    icases Hrep with ⟨Hcr, Har⟩
    unfold ctrRep
    icases Hcr with (%Hcn | ⟨%cv, %Hcv, #Hcp⟩)
    · obtain ⟨hn, rfl⟩ := Hcn
      simp only [hn, _root_.decide_true, Bool.not_true]
      wp_auto
      wp_apply wpSignStateless H M HS HC P HM hoff msg ctx m c dq hdq sk skSeed skPrf pkSeed
        slRoot sfRoot st h0 h4 so.auxRand' A2 DFrac.discard $$ [Hm Hc Hsk Har]
        as %s' ⟨Hs, Hcap, Hm, Hc, Hsk, -⟩
      · iframe
      iapply HΦ
      rw [hseq _ _ h0 h1 h2 h3 h4 hv, Option.map_none,
        show BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [st.Shape', st.Depth']) none = none from rfl]
      dsimp only
      iframe
      ipureintro; rfl
    · obtain ⟨hn, rfl⟩ := Hcv
      simp only [hn, decide_false, Bool.not_false]
      wp_auto
      icases (privateKey_fields K _ _ _).1 $$ Hsk with ⟨Hsks, Hskp, Hpub, Hst, %Hsknn⟩
      wp_apply wpLeafSelectPtr K _ st dq cv hsh $$ [Hst] as Hst
      · iframe
      ihave Hsk := (privateKey_fields K sk
        (privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st) dq).2 $$ [Hsks Hskp Hpub Hst]
      · iframe; ipureintro; exact Hsknn
      rcases hsel : BtcLean.Shrincs.shrincsSfLeafSelect (toU8 [st.Shape', st.Depth'])
        (some cv.toNat) with _ | ⟨i, h⟩
      · simp only [Option.isSome_none]
        wp_auto
        wp_apply wpSignStateless H M HS HC P HM hoff msg ctx m c dq hdq sk skSeed skPrf pkSeed
          slRoot sfRoot st h0 h4 so.auxRand' A2 DFrac.discard $$ [Hm Hc Hsk Har]
          as %s' ⟨Hs, Hcap, Hm, Hc, Hsk, -⟩
        · iframe
        iapply HΦ
        rw [hseq _ _ h0 h1 h2 h3 h4 hv,
          show Option.map (fun x => BitVec.toNat x) (some cv) = some cv.toNat from rfl, hsel]
        dsimp only
        iframe
        ipureintro; rfl
      · simp only [Option.isSome_some, Option.getD_some]
        wp_auto
        have hlt := shrincsSfLeafSelect_lt _ _ _ cv.isLt hsh hsel
        have hi : (W64 (i : Int)).toNat = i := by simp only [W64, BitVec.toNat_ofInt]; omega
        have hh : (W8 (h : Int)).toNat = h := by simp only [W8, BitVec.toNat_ofInt]; omega
        have hin : FxmssNodeInRange st (W64 (i : Int)).toNat (W8 (h : Int)).toNat := by
          rw [hi, hh]
          exact leafSelect_inRange st cv.toNat cv.isLt
            (hsh.imp id fun h => ⟨h, hbal h⟩) hsel
        have hres : statefulSign m c skSeed skPrf pkSeed slRoot sfRoot (decide (st.Shape' = W8 1))
            st.Depth'.toNat (W64 (i : Int)).toNat (W8 (h : Int)).toNat =
            BtcLean.Shrincs.shrincsSign m c
              (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ toU8 [st.Shape', st.Depth'] ++ sfRoot)
              (Option.map (fun x => BitVec.toNat x) (some cv)) A2 := by
          rw [hseq _ _ h0 h1 h2 h3 h4 hv,
            show Option.map (fun x => BitVec.toNat x) (some cv) = some cv.toNat from rfl, hsel,
            hi, hh]
        wp_apply wpSignStateful_res H M HS P HM hoff msg ctx m c dq hdq sk skSeed skPrf pkSeed
          slRoot sfRoot st h0 h3 (W64 (i : Int)) (W8 (h : Int)) eG heG hbal hin _ hres
          $$ [Hm Hc Hsk] as %s' %e ⟨Hm, Hc, Hsk, Hr⟩
        · iframe; iexact Hg
        iapply HΦ
        iframe

/-- **`Sign` is the spec's `shrincsSign`, on the code and SHA-256 hypotheses
alone.** For a private key that `GenerateKey` built from a 48-byte seed `sd`
and the structure `st` (`privateKeyOf seckey pubkey st`, where the spec's
`shrincsKeygen` returned `(seckey, pubkey)`), and option functions `ps` whose
models give the options `applyOpts`, `sk.Sign(msg, ctx, opts...)` returns
`(nil, ErrContextTooLong)` for a context over 255 bytes, and otherwise the
spec's `shrincsSign m c seckey` with the counter and randomness of those
options: the signature with a nil error, or `(nil, ErrGrindExhausted)` when
the spec fails. Every input is given back. -/
theorem wpSign_of (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HC : SliceToNodeContract (GF := GF))
    (P : PrfMsgCode) (HM : HmacCode) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (dq : DFrac) (hdq : ✓ dq) (sk : Loc)
    (sd : List UInt8) (hsd : sd.length = 48) (st : Structure) (seckey pubkey : List UInt8)
    (hk : BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) = .ok (seckey, pubkey))
    (opts : GoSlice) (ps : List (GoFunc × (SignOpts → SignOpts))) (dop : DFrac)
    (eCtx eG : GoInterface) (heG : eG ≠ interface.nil) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyOf seckey pubkey st ∗
        opts ↦*{dop} ps.map Prod.fst ∗ ([∗list] p ∈ ps, signOptionFn p.1 p.2) ∗
        globalAddr ErrContextTooLong ↦□ eCtx ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"Sign"))
        (Val #msg)) (Val #ctx)) (Val #opts))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyOf seckey pubkey st ∗
        opts ↦*{dop} ps.map Prod.fst ∗
        if 255 < c.length then ⌜s' = slice.nil ∧ e = eCtx⌝ else
        match BtcLean.Shrincs.shrincsSign m c seckey
            ((applyOpts (ps.map Prod.snd)).1.map (·.toNat)) (applyOpts (ps.map Prod.snd)).2 with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 x ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ }} := by
  obtain ⟨hv, -, skSeed, skPrf, pkSeed, slRoot, sfRoot, h0, h1, h2, h3, h4, hsec, hpk⟩ :=
    shrincsKeygen_ok sd hsd st hk
  rw [hpk, hsec]
  exact wpSign ⟨K, KS, E, hR, unmarshalContract_of M KS, appendContract_of M KS⟩
      M HS HC P HM hoff msg ctx m c dq hdq sk
    skSeed skPrf pkSeed slRoot sfRoot st h0 h1 h2 h3 h4 hv opts ps dop eCtx eG heG

end
end ShrincsGo
end Perennial
