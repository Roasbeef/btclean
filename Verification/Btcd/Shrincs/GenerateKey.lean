import Shrincs.TreeKeygen
import Shrincs.Verify

/-!
  # SHRINCS key generation

  `GenerateKey(seed, s)` checks the seed length and the structure, copies
  the seed's three 16-byte windows into `skSeed`, `skPRF` and `pkSeed`,
  builds a hasher keyed to `pkSeed`, and stores the top XMSS root of layer 4
  as `slRoot` and the FXMSS root as `sfRoot`. This module proves that the
  key it returns holds the spec's `shrincsKeygen seed (shape ‖ depth)`.

  The triples are partial correctness: they say what `GenerateKey` returns
  if it returns, not that it terminates. Their precondition holds
  `sha256Pkg` and the two error-global facts
  `globalAddr ErrInvalidSeedSize ↦□ eSeed` and
  `globalAddr ErrInvalidStructure ↦□ eS`.

  Two inputs fall outside an equality with the spec:
  - A seed whose length is not 48. Go rejects it with `ErrInvalidSeedSize`;
    the spec takes any seed and slices it, so it has no such error. The
    triple states Go's behavior for this case.
  - The error values. The package initializer, which sets
    `ErrInvalidSeedSize` and `ErrInvalidStructure` with `errors.New`, is not
    in the translated snapshot, so the triple takes the two globals' values
    `eSeed` and `eS` as parameters. Go tests `err != nil` after `validate`,
    so the triple needs `eS ≠ nil`, which `errors.New` guarantees.

  Checked claims:
  - `wpValidate`: `s.validate()` returns nil exactly for shape 0, or for
    shape 1 with depth at most 32, and `ErrInvalidStructure` otherwise.
  - `shrincsKeygen_invalid`: on any other structure the spec fails with
    `invalidFxmssStructure`.
  - `shrincsKeygen_valid`: on a valid structure and a 48-byte seed the spec
    returns a key pair whose fields are the seed windows and the two roots.
  - `wpGenerateKey`: for a 48-byte seed, `GenerateKey` returns the error
    exactly when the spec fails, and otherwise a fresh private key equal to
    `privateKeyOf seckey pubkey s` for the spec's `(seckey, pubkey)`.
  - `wpGenerateKey_of`: the same, with the marshaling contract discharged.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- A byte equals the constant `k`, for `k < 256`, exactly when its natural
number is `k`. -/
theorem w8_eq_iff_toNat (sh : w8) (k : Nat) (hk : k < 256) :
    sh = W8 (k : Int) ↔ sh.toNat = k := by
  constructor
  · rintro rfl; simp only [W8, BitVec.toNat_ofInt]; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp only [W8, BitVec.toNat_ofInt, h]; omega

/-- For a structure that is neither unbalanced nor balanced of depth at most
32, the spec's `shrincsKeygen` fails with `invalidFxmssStructure` on every
seed. -/
theorem shrincsKeygen_invalid (sd : List UInt8) (sh dp : w8)
    (hv : ¬(sh = W8 0 ∨ (sh = W8 1 ∧ dp.toNat ≤ 32))) :
    BtcLean.Shrincs.shrincsKeygen sd (toU8 [sh, dp]) = .error .invalidFxmssStructure := by
  rw [show (W8 0 : w8) = W8 ((0 : Nat) : Int) from rfl, show (W8 1 : w8) = W8 ((1 : Nat) : Int) from rfl,
    w8_eq_iff_toNat sh 0 (by norm_num), w8_eq_iff_toNat sh 1 (by norm_num)] at hv
  simp only [BtcLean.Shrincs.shrincsKeygen, toU8, List.map, UInt8.toNat_ofBitVec,
    BtcLean.Shrincs.fxmssShapeUnbalanced, BtcLean.Shrincs.fxmssShapeBalanced,
    BtcLean.Shrincs.bxmssMaxDepth]
  split_ifs <;> first | rfl | omega

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `s.validate()` returns nil when the shape is 0, or the shape is 1 and the
depth is at most 32, and returns the value `eS` of `ErrInvalidStructure`
otherwise. -/
theorem wpValidate (K : ShrincsCode) (s : Structure) (eS : GoInterface) :
    {{ (globalAddr ErrInvalidStructure ↦□ eS : IProp GF) }}
      (App (Val (s @!! Structure.ty @!! go!"validate")) (Val #()))
    {{ RET #(if s.Shape' = W8 0 ∨ (s.Shape' = W8 1 ∧ s.Depth'.toNat ≤ 32) then
          interface.nil else eS); True }} := by
  have := K.structure_type; have := K.shape_type
  wp_start as #Hg
  wp_auto
  by_cases h0 : s.Shape' = W8 0
  · simp only [h0, _root_.decide_true]
    wp_auto
    simp only [_root_.true_or, ↓reduceIte]
    iapply HΦ; itrivial
  simp only [h0, decide_false]
  wp_auto
  by_cases h1 : s.Shape' = W8 1
  · simp only [h1, _root_.decide_true]
    wp_auto
    by_cases hd : s.Depth'.toNat ≤ 32
    · have hz : ¬ uint.Z (W8 32) < uint.Z s.Depth' := by
        simp only [uint.Z, show (W8 32 : w8).toNat = 32 from rfl]; omega
      simp only [hz, decide_false]
      wp_auto
      simp only [hd, _root_.and_self, _root_.or_true, ↓reduceIte]
      iapply HΦ; itrivial
    · have hz : uint.Z (W8 32) < uint.Z s.Depth' := by
        simp only [uint.Z, show (W8 32 : w8).toNat = 32 from rfl]; omega
      simp only [hz, _root_.decide_true]
      wp_auto
      simp only [hd, _root_.and_false, _root_.or_false, ↓reduceIte]
      iapply HΦ; itrivial
  simp only [h1, decide_false]
  wp_auto
  simp only [_root_.false_and, _root_.or_false, ↓reduceIte]
  iapply HΦ; itrivial

/-- Through a pointer `sp` to `s`, `sp.validate()` returns what `s.validate()`
returns and gives the points-to back. -/
theorem wpValidatePtr (K : ShrincsCode) (sp : Loc) (s : Structure) (dq : DFrac) (eS : GoInterface) :
    {{ (sp ↦{dq} s ∗ globalAddr ErrInvalidStructure ↦□ eS : IProp GF) }}
      (App (Val (sp @!! go.GoType.PointerType Structure.ty @!! go!"validate")) (Val #()))
    {{ RET #(if s.Shape' = W8 0 ∨ (s.Shape' = W8 1 ∧ s.Depth'.toNat ≤ 32) then
          interface.nil else eS); sp ↦{dq} s }} := by
  have := K.structure_type; have := K.shape_type
  wp_start as ⟨Hs, #Hg⟩
  wp_auto
  wp_apply wpValidate K s eS
  · iexact Hg
  iapply HΦ; iframe

/-- A private key's points-to is its four fields' points-tos. -/
theorem privateKey_fields (K : ShrincsCode) (l : Loc) (v : PrivateKey) (dq : DFrac) :
    (l ↦{dq} v : IProp GF) ⊣⊢
      (structFieldRef PrivateKey go!"skSeed" l ↦{dq} v.skSeed' ∗
        structFieldRef PrivateKey go!"skPRF" l ↦{dq} v.skPRF' ∗
        structFieldRef PrivateKey go!"pub" l ↦{dq} v.pub' ∗
        structFieldRef PrivateKey go!"structure" l ↦{dq} v.structure' ∗ ⌜l ≠ null⌝) := by
  have := K.node_type; have := K.publicKey_type; have := K.privateKey_type
  have := K.structure_type; have := K.shape_type
  rw [typedPointsto_unseal_eq]
  simp only [typedPointstoDef]
  constructor
  · iintro ⟨⟨Ha, Hb, Hc, Hd, -⟩, %Hn⟩
    iframe
    ipureintro; exact Hn
  · iintro ⟨Ha, Hb, Hc, Hd, %Hn⟩
    isplitl
    · iframe
    · ipureintro; exact Hn

/-- `copy(a[:], seed[lo:hi])` into a 16-byte array `a`, for a seed slice
holding `sd` and a window `[k, k + 16)` of it, stores bytes `k` to `k + 16` of
`sd` in `a` and gives the seed back. -/
theorem wpCopySeedWindow (l : Loc) (B : List w8) (hB : B.length = 16) (seed : GoSlice)
    (sd : List UInt8) (dq : DFrac) (lo hi : w64) (k : Nat) (hlo : sint.Z lo = k)
    (hhi : sint.Z hi = k + 16) (hk : k + 16 ≤ sd.length) :
    {{ (l ↦ (array.mk 16 B : GoArray w8 16) ∗ seed ↦*{dq} ofU8 sd : IProp GF) }}
      (App (App (Val #(functions go.copy [go.byte.SliceType]))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 16 - W64 0)
          (W64 16 - W64 0))))
        (Val #(slice.slice seed w8 lo hi)))
    {{ (r : w64), RET #r; l ↦ (array.mk 16 (ofU8 (BtcLean.Shrincs.slice sd k (k + 16))) :
          GoArray w8 16) ∗ seed ↦*{dq} ofU8 sd }} := by
  iintro %Φ ⟨Hl, Hs⟩ HΦ
  ihave %Hsl := ownSlice_len $$ Hs
  have hsd : (ofU8 sd).length = sd.length := by simp [ofU8]
  have hlen : sd.length = (sint.Z seed.len).toNat := by simpa [ofU8] using Hsl.1
  have hlen0 := Hsl.2
  have hsplit := ownSlice_slice (GF := GF) (V := w8) lo hi seed dq (ofU8 sd)
    ⟨by omega, by omega, by omega⟩
  rw [show sint.nat lo = k by simp only [sint.nat, hlo]; omega,
    show sint.nat hi = k + 16 by simp only [sint.nat, hhi]; omega, subslice_ofU8] at hsplit
  icases hsplit.1 $$ Hs with ⟨H1, H2, H3⟩
  have wl := array_window (V := w8) (GF := GF) l 16 0 16 B (DFrac.own 1) (by omega) le_rfl
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wl
  rw [show sint.Z (W64 0) = 0 from rfl]
  icases wl $$ Hl with ⟨Hls, Hlw⟩
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hls H2] as %r ⟨%Hr, Hls, H2⟩
  · iframe
  have hw : (ofU8 (BtcLean.Shrincs.slice sd k (k + 16))).length = 16 := by
    simp only [ofU8, List.length_map, BtcLean.Shrincs.slice_length hk]; omega
  have hB16 : (B.take 16).length = 16 := by simp [hB]
  rw [hB16, List.take_of_length_le (l := ofU8 (BtcLean.Shrincs.slice sd k (k + 16))) (by omega),
    List.drop_of_length_le (l := B.take 16) (by omega), List.append_nil]
  ihave Hl := Hlw $$ %_ %hw Hls
  ihave Hs := hsplit.2 $$ [H1 H2 H3]
  · iframe
  rw [List.drop_of_length_le (l := B) (by omega), List.append_nil]
  iapply HΦ
  iframe

/-- The Go private key that holds the spec's secret key `seckey` and public
key `pubkey`. -/
noncomputable def privateKeyOf (seckey pubkey : List UInt8) (st : Structure) : PrivateKey :=
  PrivateKey.mk (array.mk 16 (ofU8 (BtcLean.Shrincs.slice seckey 0 16)))
    (array.mk 16 (ofU8 (BtcLean.Shrincs.slice seckey 16 32)))
    (publicKeyOf (BtcLean.Shrincs.slice pubkey 0 16) (BtcLean.Shrincs.slice pubkey 16 32)
      (BtcLean.Shrincs.slice pubkey 32 48)) st

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- For a 48-byte seed and a structure that is unbalanced or balanced of depth
at most 32, the spec's `shrincsKeygen` returns a key pair, and the Go private
key that holds it has the seed's three 16-byte windows as `skSeed`, `skPRF` and
`pkSeed`, the layer-4 XMSS root as `slRoot`, and the FXMSS root as `sfRoot`. -/
theorem shrincsKeygen_valid (sd : List UInt8) (hsd : sd.length = 48) (st : Structure)
    (hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32)) :
    ∃ seckey pubkey,
      BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) = .ok (seckey, pubkey) ∧
      privateKeyOf seckey pubkey st = PrivateKey.mk
        (array.mk 16 (ofU8 (BtcLean.Shrincs.slice sd 0 16)))
        (array.mk 16 (ofU8 (BtcLean.Shrincs.slice sd 16 32)))
        (publicKeyOf (BtcLean.Shrincs.slice sd 32 48)
          (BtcLean.Shrincs.xmssNode (BtcLean.Shrincs.slice sd 0 16) 0 9
            (BtcLean.Shrincs.slice sd 32 48) 4 0)
          (BtcLean.Shrincs.fxmssNode (BtcLean.Shrincs.slice sd 0 16) 0 255
            (BtcLean.Shrincs.slice sd 32 48) (decide (st.Shape' = W8 1)) st.Depth'.toNat)) st := by
  have e1 := w8_eq_iff_toNat st.Shape' 1 (by norm_num)
  have e0 := w8_eq_iff_toNat st.Shape' 0 (by norm_num)
  simp only [Nat.cast_one, Nat.cast_zero] at e0 e1
  have hv' : st.Shape'.toNat = 0 ∨ (st.Shape'.toNat = 1 ∧ st.Depth'.toNat ≤ 32) := by
    rw [← e0, ← e1]; exact hv
  have hb : decide (st.Shape' = W8 1) = decide (st.Shape'.toNat = 1) := _root_.decide_eq_decide.mpr e1
  have hl : ∀ a b, b ≤ 48 → (BtcLean.Shrincs.slice sd a b).length = b - a := fun a b hb =>
    BtcLean.Shrincs.slice_length (by omega)
  set s0 := BtcLean.Shrincs.slice sd 0 16 with hs0
  set s1 := BtcLean.Shrincs.slice sd 16 32 with hs1
  set s2 := BtcLean.Shrincs.slice sd 32 48 with hs2
  set X := BtcLean.Shrincs.xmssNode s0 0 9 s2 4 0 with hX
  set F := BtcLean.Shrincs.fxmssNode s0 0 255 s2 (decide (st.Shape' = W8 1)) st.Depth'.toNat
    with hF
  have l0 : s0.length = 16 := hl 0 16 (by norm_num)
  have l1 : s1.length = 16 := hl 16 32 (by norm_num)
  have l2 : s2.length = 16 := hl 32 48 le_rfl
  have lX : X.length = 16 := BtcLean.Shrincs.xmssNode_length ..
  have lF : F.length = 16 := BtcLean.Shrincs.fxmssNode_length ..
  refine ⟨s0 ++ s1 ++ s2 ++ X ++ toU8 [st.Shape', st.Depth'] ++ F, s2 ++ X ++ F, ?_, ?_⟩
  · simp only [BtcLean.Shrincs.shrincsKeygen, toU8, List.map, UInt8.toNat_ofBitVec,
      BtcLean.Shrincs.fxmssShapeUnbalanced, BtcLean.Shrincs.fxmssShapeBalanced,
      BtcLean.Shrincs.bxmssMaxDepth, BtcLean.Shrincs.sphxXmssHeight,
      BtcLean.Shrincs.sphxLayerCount, BtcLean.Shrincs.fxmssHeight, hF, hb]
    split_ifs <;> first | omega | rfl
  · simp only [privateKeyOf]
    rw [BtcLean.Shrincs.slice_eq_of_eq_append (a := []) (m := s0) (i := 0) (j := 16)
        (b := s1 ++ s2 ++ X ++ toU8 [st.Shape', st.Depth'] ++ F) (by simp) rfl (by omega),
      BtcLean.Shrincs.slice_eq_of_eq_append (a := s0) (m := s1) (i := 16) (j := 32)
        (b := s2 ++ X ++ toU8 [st.Shape', st.Depth'] ++ F) (by simp) l0 (by omega),
      BtcLean.Shrincs.slice_eq_of_eq_append (a := []) (m := s2) (b := X ++ F) (i := 0) (j := 16)
        (by simp) rfl (by omega),
      BtcLean.Shrincs.slice_eq_of_eq_append (a := s2) (m := X) (b := F) (i := 16) (j := 32) rfl l2
        (by omega),
      BtcLean.Shrincs.slice_eq_of_eq_append (a := s2 ++ X) (m := F) (b := []) (i := 32) (j := 48)
        (by simp) (by simp [l2, lX]) (by omega)]

/-- **`GenerateKey` is the spec's `shrincsKeygen`.** For a seed slice holding
`sd` and a structure `st`, with the error globals holding `eSeed` and a
non-nil `eS`, `GenerateKey(seed, st)` gives the seed back and returns
`(nil, eSeed)` when `sd` is not 48 bytes long; otherwise it returns
`(nil, eS)` when `shrincsKeygen sd (shape ‖ depth)` fails, and a pointer to a
fresh private key `privateKeyOf seckey pubkey st` with a nil error when it
returns `(seckey, pubkey)`. -/
theorem wpGenerateKey (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (seed : GoSlice) (sd : List UInt8) (dq : DFrac) (st : Structure)
    (eSeed eS : GoInterface) (heS : eS ≠ interface.nil) :
    {{ (sha256Pkg ∗ seed ↦*{dq} ofU8 sd ∗ globalAddr ErrInvalidSeedSize ↦□ eSeed ∗
        globalAddr ErrInvalidStructure ↦□ eS : IProp GF) }}
      (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #st))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); seed ↦*{dq} ofU8 sd ∗
        if sd.length ≠ 48 then ⌜l = null ∧ e = eSeed⌝ else
        match BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) with
        | .error _ => ⌜l = null ∧ e = eS⌝
        | .ok (seckey, pubkey) => ⌜e = interface.nil⌝ ∗ l ↦ privateKeyOf seckey pubkey st }} := by
  have K := H.code
  have := K.GenerateKey_unfold; have := K.privateKey_type; have := K.publicKey_type
  have := K.structure_type; have := K.shape_type; have := K.node_type; have := K.hasher_type
  wp_start as ⟨Hseed, #Hg1, #Hg2⟩
  ihave %Hsl := ownSlice_len $$ Hseed
  wp_auto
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
  wp_apply wpValidatePtr K s_ptr st _ eS $$ [s] as s
  · iframe; iexact Hg2
  by_cases hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 32)
  swap
  · obtain ⟨i, rfl⟩ : ∃ i, eS = GoInterface.ok i := by
      cases eS with
      | nil => exact absurd rfl heS
      | ok i => exact ⟨i, rfl⟩
    simp only [hv, ↓reduceIte]
    wp_auto
    simp only [shrincsKeygen_invalid sd _ _ hv, ne_eq, not_true_eq_false, ↓reduceIte]
    iapply HΦ
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  simp only [hv, ↓reduceIte]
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
  icases (privateKey_fields K _ _ _).1 $$ sk with ⟨Hsks, Hskp, Hpub, Hst, %Hnn⟩
  icases (publicKey_fields K _ _ _).1 $$ Hpub with ⟨Hpks, Hslr, Hsfr, %Hpn⟩
  have hz : (zeroValDef : node) = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  have hzp : (zeroValDef : PublicKey).pkSeed' = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  have hzl : ((List.replicate 16 (W8 0)) : List w8).length = 16 := by simp
  rw [hz, hzp]
  simp only [hb1, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl seed sd dq (W64 0) (W64 16) 0 rfl rfl (by omega)
    $$ [Hsks Hseed] as %r1 ⟨Hsks, Hseed⟩
  · iframe
  simp only [hb2, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl seed sd dq (W64 16) (W64 32) 16 rfl rfl (by omega)
    $$ [Hskp Hseed] as %r2 ⟨Hskp, Hseed⟩
  · iframe
  simp only [hb3, _root_.and_self, ↓reduceIte]
  wp_apply wpCopySeedWindow _ _ hzl seed sd dq (W64 32) (W64 48) 32 rfl rfl (by omega)
    $$ [Hpks Hseed] as %r3 ⟨Hpks, Hseed⟩
  · iframe
  wp_apply wpNewHasher K H.sha H.generic M _ (BtcLean.Shrincs.slice sd 32 (32 + 16)) _
    $$ [Hpkg Hpks] as %t ⟨Hpks, Hr⟩
  · iframe
  have hl16 : ∀ k, k ≤ 32 → (BtcLean.Shrincs.slice sd k (k + 16)).length = 16 := fun k hk => by
    simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop]; omega
  wp_apply wpXmssNode marshaledSha256 H HS t (BtcLean.Shrincs.slice sd 32 (32 + 16)) _
    (BtcLean.Shrincs.slice sd 0 (0 + 16)) _ (W8 4) (W64 0) (hl16 0 (by norm_num)) 9 (W32 0) (W32 9) rfl
    (by norm_num) $$ [Hpkg Hr Hsks] as ⟨Hr, Hsks⟩
  · iframe
  have hbal : st.Shape' = W8 1 → st.Depth'.toNat ≤ 64 := fun h1 => by
    rcases hv with h0 | ⟨-, hd⟩
    · rw [h0] at h1; exact absurd (congrArg BitVec.toNat h1) (by simp [W8])
    · exact hd.trans (by decide)
  have hrange : FxmssNodeInRange st (W64 0 : w64).toNat 255 :=
    ⟨by simp, le_rfl, fun _ => by simp, fun _ => by simp⟩
  wp_auto
  wp_apply wpFxmssNode marshaledSha256 H HS t (BtcLean.Shrincs.slice sd 32 (32 + 16)) _
    (BtcLean.Shrincs.slice sd 0 (0 + 16)) _ st hbal (hl16 0 (by norm_num)) 255 (W64 0) (W8 255) rfl hrange
    $$ [Hpkg Hr Hsks] as ⟨Hr, Hsks⟩
  · iframe
  obtain ⟨seckey, pubkey, hk, hpriv⟩ := shrincsKeygen_valid sd hsd st hv
  simp only [hk, ne_eq, not_true_eq_false, ↓reduceIte, hpriv, Nat.reduceAdd]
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
  have hq := privateKey_fields (GF := GF) K sk_ptr (PrivateKey.mk
    (array.mk 16 (ofU8 (BtcLean.Shrincs.slice sd 0 16)))
    (array.mk 16 (ofU8 (BtcLean.Shrincs.slice sd 16 32)))
    (publicKeyOf (BtcLean.Shrincs.slice sd 32 48)
      (BtcLean.Shrincs.xmssNode (BtcLean.Shrincs.slice sd 0 16) 0 9
        (BtcLean.Shrincs.slice sd 32 48) 4 0)
      (BtcLean.Shrincs.fxmssNode (BtcLean.Shrincs.slice sd 0 16) 0 255
        (BtcLean.Shrincs.slice sd 32 48) (decide (st.Shape' = W8 1)) st.Depth'.toNat)) st)
    (DFrac.own 1)
  ihave Hsk := hq.2 $$ [Hsks Hskp Hpub Hst]
  · iframe; ipureintro; exact Hnn
  iapply HΦ
  iframe
  ipureintro; rfl

/-- `wpGenerateKey` with the hasher hypotheses built from the SHRINCS and
SHA-256 code assumptions, the generic SHA-256 implementation, the FIPS
service indicator's specification and the marshaling code, so that the
`UnmarshalContract` is proved rather than assumed. -/
theorem wpGenerateKey_of (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (seed : GoSlice) (sd : List UInt8) (dq : DFrac) (st : Structure)
    (eSeed eS : GoInterface) (heS : eS ≠ interface.nil) :
    {{ (sha256Pkg ∗ seed ↦*{dq} ofU8 sd ∗ globalAddr ErrInvalidSeedSize ↦□ eSeed ∗
        globalAddr ErrInvalidStructure ↦□ eS : IProp GF) }}
      (App (App (Val (@! GenerateKey)) (Val #seed)) (Val #st))
    {{ (l : Loc) (e : GoInterface), RET (PairV #l #e); seed ↦*{dq} ofU8 sd ∗
        if sd.length ≠ 48 then ⌜l = null ∧ e = eSeed⌝ else
        match BtcLean.Shrincs.shrincsKeygen sd (toU8 [st.Shape', st.Depth']) with
        | .error _ => ⌜l = null ∧ e = eS⌝
        | .ok (seckey, pubkey) => ⌜e = interface.nil⌝ ∗ l ↦ privateKeyOf seckey pubkey st }} :=
  wpGenerateKey ⟨K, KS, E, hR, unmarshalContract_of M KS, appendContract_of M KS⟩
      M HS seed sd dq st eSeed eS heS

end
end ShrincsGo
end Perennial
