import Shrincs.FxmssSign
import Shrincs.SignStateless
import Shrincs.VerifyStateful

/-!
  # Stateful signing

  `sk.signStateful(msg, ctx, index, height)` builds the bound message
  `[0, len(ctx)] ‖ ctx ‖ slRoot ‖ msg` as four slices, takes the randomizer
  `R = prfMsgSF(skPRF, pkSeed, height, index, m)` and the digest
  `hMsgSF(R, pkSeed, sfRoot, height, index, m)`, writes `height ‖ R` and the
  last `leafIndexSize(255 - height)` bytes of the big-endian index into a new
  slice, and returns `fxmssSign` of the digest appended to it. This module
  proves it returns the spec's stateful branch of `shrincsSign`, named here
  `statefulSign`: the signature when `fxmssSign` succeeds, and `(nil,
  ErrGrindExhausted)` when the WOTS+C grind fails.

  The leaf `(index, height)` must be in `FxmssNodeInRange`, which
  `leafSelect`'s output is, and the balanced depth at most 64.

  Checked claims:
  - `toBytesBE_add`, `drop_toBytesBE_8`: the last `k` of the eight big-endian
    bytes of a number are its `k`-byte encoding.
  - `wpSignStateful`: `signStateful` returns `statefulSign`.
  - `wpSignStateful_res`: the same with the result named.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The stateful branch of the spec's `shrincsSign` at leaf `(i, h)`: the
randomizer `R = prfMsgSf`, the digest `hMsgSf` of the bound message
`contextPrefix c ‖ slRoot ‖ m`, and the signature `h ‖ R ‖ index bytes ‖
fxmssSign`, or the error `fxmssSign` returns. -/
def statefulSign (m c skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (bal : Bool)
    (depth i h : Nat) : Except BtcLean.Shrincs.ShrincsError (List UInt8) :=
  let bm := BtcLean.Shrincs.contextPrefix c ++ slRoot ++ m
  let r := BtcLean.Shrincs.prfMsgSf skPrf pkSeed h i bm
  let dg := BtcLean.Shrincs.hMsgSf r pkSeed sfRoot h i bm
  do
    let fx ← BtcLean.Shrincs.fxmssSign dg skSeed i h pkSeed bal depth
    return BtcLean.Shrincs.toBytesBE 1 h ++ r ++
      BtcLean.Shrincs.toBytesBE (BtcLean.Shrincs.leafIndexSize (BtcLean.Shrincs.fxmssHeight - h)) i
      ++ fx

/-- The big-endian bytes of `n` in `a + b` bytes are its high part in `a`
bytes followed by its low `b` bytes. -/
theorem toBytesBE_add (a b n : Nat) :
    BtcLean.Shrincs.toBytesBE (a + b) n =
      BtcLean.Shrincs.toBytesBE a (n / 256 ^ b) ++ BtcLean.Shrincs.toBytesBE b n := by
  induction b generalizing n with
  | zero => simp [BtcLean.Shrincs.toBytesBE]
  | succ b ih =>
    rw [← Nat.add_assoc, BtcLean.Shrincs.toBytesBE, ih, BtcLean.Shrincs.toBytesBE,
      List.append_assoc, Nat.div_div_eq_div_mul, ← pow_succ']

/-- The last `k ≤ 8` of the eight big-endian bytes of `n` are its `k`-byte
big-endian encoding. -/
theorem drop_toBytesBE_8 (k n : Nat) (hk : k ≤ 8) :
    (BtcLean.Shrincs.toBytesBE 8 n).drop (8 - k) = BtcLean.Shrincs.toBytesBE k n := by
  have h := toBytesBE_add (8 - k) k n
  rw [show 8 - k + k = 8 by omega] at h
  rw [h, List.drop_left' (by simp)]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- For a message and context slice holding `m` and `c`, a private key whose
fields hold `skSeed`, `skPrf`, `pkSeed`, a 16-byte `slRoot` and `sfRoot`, a leaf
`(index, height)` in range, and a non-nil `ErrGrindExhausted`,
`sk.signStateful(msg, ctx, index, height)` returns a fresh slice holding the
spec's stateful signature and nil when `statefulSign` succeeds, and `(nil, eG)`
when it fails, and gives every input back. -/
theorem wpSignStateful (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (P : PrfMsgCode) (HM : HmacCode)
    (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (dq : DFrac) (hdq : ✓ dq) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (hss : skSeed.length = 16) (hsl : slRoot.length = 16)
    (index : w64) (height : w8) (eG : GoInterface) (heG : eG ≠ interface.nil)
    (hbal : st.Shape' = W8 1 → st.Depth'.toNat ≤ 64)
    (hin : FxmssNodeInRange st index.toNat height.toNat) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"signStateful"))
        (Val #msg)) (Val #ctx)) (Val #index)) (Val #height))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st ∗
        match statefulSign m c skSeed skPrf pkSeed slRoot sfRoot (decide (st.Shape' = W8 1))
            st.Depth'.toNat index.toNat height.toNat with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 x ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type; have := K.publicKey_type
  have := K.privateKey_type; have := K.structure_type; have := K.shape_type
  have := K.bigEndian_type
  have := HS.low; have := HS.high
  iintro %Φ ⟨#Hpkg, #Hfips, Hm, Hc, Hsk, #Hg⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpContextPrefix K ctx as %cp Hcp
  imod ownSlice_update_to_dfrac dq _ _ hdq $$ Hcp with Hcp
  icases (privateKey_fields K _ _ _).1 $$ Hsk with ⟨Hsks, Hskp, Hpub, Hst, %Hsknn⟩
  icases (publicKey_fields K _ _ _).1 $$ Hpub with ⟨Hpks, Hslr, Hsfr, %Hpknn⟩
  simp only [privateKeyMk, publicKeyOf]
  have wsl := array_window (V := w8) (GF := GF)
    (structFieldRef PublicKey go!"slRoot" (structFieldRef PrivateKey go!"pub" sk)) 16 0 16
    (ofU8 slRoot) dq (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wsl
  icases wsl $$ Hslr with ⟨Hsls, Hslw⟩
  rw [show sint.Z (W64 0) = 0 from rfl]
  wp_apply wp_slice_literal [cp, ctx,
    slice.mk (arrayIndexRef w8 0 (structFieldRef PublicKey go!"slRoot"
      (structFieldRef PrivateKey go!"pub" sk))) (W64 16 - W64 0) (W64 16 - W64 0), msg]
  isplitr
  · ipureintro; rfl
  iintro %ms ⟨Hms, -⟩
  wp_auto
  set sls := slice.mk (arrayIndexRef w8 0 (structFieldRef PublicKey go!"slRoot"
    (structFieldRef PrivateKey go!"pub" sk))) (W64 16 - W64 0) (W64 16 - W64 0) with hsls
  set MS := [[W8 0, W8 (sint.Z ctx.len)], ofU8 c, List.take 16 (ofU8 slRoot), ofU8 m] with hMS
  ihave Hlist : iprop([∗list] p ∈ [cp, ctx, sls, msg].zip MS, p.1 ↦*{dq} p.2)
    $$ [Hcp Hc Hsls Hm]
  · simp only [hMS, List.zip_cons_cons, List.zip_nil_right]
    iframe
    iapply BigSepL.bigSepL_nil.2
    itrivial
  wp_apply wpPrfMsgSF K P HM H.sha H.generic H.record hoff _ _ skPrf pkSeed dq dq height index _
    [cp, ctx, sls, msg] MS (DFrac.own 1) dq rfl $$ [Hpkg Hfips Hskp Hpks Hms Hlist]
    as ⟨Hskp, Hpks, Hms, Hlist⟩
  · iframe
  set R := BtcLean.Shrincs.prfMsgSf skPrf pkSeed height.toNat index.toNat (toU8 MS.flatten)
    with hR
  have hRl : R.length = 16 := BtcLean.Shrincs.prfMsgSf_length ..
  wp_apply wpHMsgSF K H.sha H.generic H.record r_ptr _ _ R pkSeed sfRoot (DFrac.own 1) dq dq
    height index _ [cp, ctx, sls, msg] MS (DFrac.own 1) dq rfl $$ [Hpkg r Hpks Hsfr Hms Hlist]
    as ⟨r, Hpks, Hsfr, Hms, Hlist⟩
  · iframe
  have hdepth : (W8 255 - height).toNat = 255 - height.toNat := by
    rw [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl]
    have := height.isLt; omega
  obtain ⟨d, hdd⟩ : ∃ d, d = 255 - height.toNat := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (min d 64 + 7) / 8 := ⟨_, rfl⟩
  have hk8 : k ≤ 8 := by omega
  wp_apply wpLeafIndexSize K (W8 255 - height)
  rw [hdepth, ← hdd, ← hk]
  have hcapv : W64 17 + W64 (k : Int) + W64 2 + W64 512 + W64 (uint.Z (W8 255 - height)) * W64 16 =
      W64 ((531 + k + 16 * d : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq
    simp only [uint.Z, hdepth, ← hdd, W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofInt]
    push_cast
    omega
  rw [hcapv]
  have hcz := sint_W64_nat (531 + k + 16 * d) (by omega)
  wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 ((531 + k + 16 * d : Nat) : Int))
    (by rw [hcz]; exact ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega⟩)
    as %s0 ⟨Hs, Hcap, -⟩
  wp_apply wp_slice_literal (V := w8) (ofU8 (BtcLean.Shrincs.toBytesBE 1 height.toNat))
  isplitr
  · ipureintro; rw [be8]
  iintro %p ⟨Hp, -⟩
  wp_auto
  wp_apply wp_slice_append (V := w8) s0 (ofU8 []) _ _ (DFrac.own 1) $$ [Hs Hcap Hp]
    as %s1 ⟨Hs, Hcap, -⟩
  · iframe
  rw [← List.map_append]
  wp_apply wpAppendNode _ _ r_ptr R (DFrac.own 1) hRl $$ [Hs Hcap r] as %s2 ⟨Hs, Hcap, r⟩
  · iframe
  wp_auto
  ihave #Hle := bigEndian_global (zero_val _) K.bigEndian_nonnull
  have hp := wpPutUint64At (GF := GF) (zero_val _) idxBytes_ptr 8 0
    (List.replicate 8 (W8 0)) index (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.zero_add, List.take_zero, List.nil_append,
    List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil] at hp
  rw [show (zero_val (GoArray w8 8)) = array.mk 8 (List.replicate 8 (W8 0)) from rfl]
  wp_method_call
  wp_auto
  rw [show sint.Z (W64 0) = 0 from rfl]
  wp_apply hp $$ [idxBytes] with idxBytes
  · iexact idxBytes
  have hsub : W64 8 - W64 (k : Int) = W64 ((8 - k : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq; simp [W64]; omega
  have h8k : sint.Z (W64 ((8 - k : Nat) : Int)) = ((8 - k : Nat) : Int) := by
    have : ((8 - k : Nat) : Int) < 2 ^ 63 := by omega
    word
  have h8 : sint.Z (W64 8) = 8 := rfl
  have hbd : 0 ≤ sint.Z (W64 ((8 - k : Nat) : Int)) ∧ sint.Z (W64 ((8 - k : Nat) : Int)) ≤
      sint.Z (W64 8) ∧ sint.Z (W64 8) ≤ 8 := by
    rw [h8k, h8]; omega
  rw [hsub]
  simp only [hbd, _root_.and_self, ↓reduceIte]
  rw [h8k]
  have wl := array_window (V := w8) (GF := GF) idxBytes_ptr 8 (8 - k) 8
    (ofU8 (BtcLean.Shrincs.toBytesBE 8 index.toNat)) (DFrac.own 1) (by omega) (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat] at wl
  icases wl $$ idxBytes with ⟨Hls, Hlw⟩
  have hib : ((ofU8 (BtcLean.Shrincs.toBytesBE 8 index.toNat)).drop (8 - k)).take (8 - (8 - k)) =
      ofU8 (BtcLean.Shrincs.toBytesBE k index.toNat) := by
    rw [show 8 - (8 - k) = k by omega]
    simp only [ofU8, ← List.map_drop, drop_toBytesBE_8 k _ hk8, ← List.map_take]
    rw [List.take_of_length_le (by simp)]
  rw [hib]
  wp_apply wp_slice_append (V := w8) s2 _ _ _ (DFrac.own 1) $$ [Hs Hcap Hls]
    as %s3 ⟨Hs, Hcap, -⟩
  · iframe
  rw [← List.map_append]
  wp_auto
  wp_apply wpNewHasher K H.sha H.generic M _ pkSeed dq $$ [Hpkg Hpks] as %t ⟨Hpks, Hr⟩
  · iframe
  set DG := BtcLean.Shrincs.hMsgSf R pkSeed sfRoot height.toNat index.toNat (toU8 MS.flatten)
    with hDG
  have hDGl : DG.length = 32 := by
    simp [hDG, BtcLean.Shrincs.hMsgSf, BtcLean.Sha256.sha256_length]
  simp only [hMS, List.zip_cons_cons, List.zip_nil_right]
  icases Hlist with ⟨Hcp, Hc, Hsls, Hm, -⟩
  ihave Hslr := Hslw $$ %(List.take 16 (ofU8 slRoot)) %(by simp [ofU8, hsl]) Hsls
  rw [List.take_append_drop]
  ihave %Hcl := ownSlice_len $$ Hc
  have hcl : sint.Z ctx.len = c.length := by
    have h1 : (ofU8 c).length = (sint.Z ctx.len).toNat := Hcl.1
    simp only [ofU8, List.length_map] at h1
    have h2 : 0 ≤ sint.Z ctx.len := Hcl.2
    omega
  have hbm : toU8 MS.flatten = BtcLean.Shrincs.contextPrefix c ++ slRoot ++ m := by
    rw [hMS, boundMessage_eq _ c slRoot m hcl hsl, List.append_assoc]
  have hspec : statefulSign m c skSeed skPrf pkSeed slRoot sfRoot (decide (st.Shape' = W8 1))
      st.Depth'.toNat index.toNat height.toNat =
      (BtcLean.Shrincs.fxmssSign DG skSeed index.toNat height.toNat pkSeed
        (decide (st.Shape' = W8 1)) st.Depth'.toNat).bind (fun fx =>
          .ok (BtcLean.Shrincs.toBytesBE 1 height.toNat ++ R ++
            BtcLean.Shrincs.toBytesBE k index.toNat ++ fx)) := by
    have hsize : BtcLean.Shrincs.leafIndexSize (BtcLean.Shrincs.fxmssHeight - height.toNat) =
        k := by rw [hk, hdd]; rfl
    simp only [statefulSign, hDG, hR, hbm, hsize]
    rfl
  have hp := privateKey_fields (GF := GF) K sk
    (privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st) dq
  have hq := publicKey_fields (GF := GF) K (structFieldRef PrivateKey go!"pub" sk)
    (publicKeyOf pkSeed slRoot sfRoot) dq
  simp only [privateKeyMk, publicKeyOf] at hp hq
  rw [hspec]
  rcases hres : BtcLean.Shrincs.fxmssSign DG skSeed index.toNat height.toNat pkSeed
      (decide (st.Shape' = W8 1)) st.Depth'.toNat with err | x
  · wp_apply wpFxmssSign_res marshaledSha256 H HS t pkSeed s3 _ digest_ptr DG (DFrac.own 1) _
      skSeed dq index height st eG heG hDGl hss hbal hin _ hres
      $$ [Hpkg Hr Hs Hcap digest Hsks] as %s4 %e4 ⟨Hr, Hd, Hsks, %he, -, -⟩
    · iframe; iexact Hg
    obtain ⟨rfl, rfl⟩ := he
    ihave Hpub := hq.2 $$ [Hpks Hslr Hsfr]
    · iframe; ipureintro; exact Hpknn
    ihave Hsk := hp.2 $$ [Hsks Hskp Hpub Hst]
    · iframe; ipureintro; exact Hsknn
    iapply HΦ
    dsimp only [Except.bind]
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  · wp_apply wpFxmssSign_res marshaledSha256 H HS t pkSeed s3 _ digest_ptr DG (DFrac.own 1) _
      skSeed dq index height st eG heG hDGl hss hbal hin _ hres
      $$ [Hpkg Hr Hs Hcap digest Hsks] as %s4 %e4 ⟨Hr, Hd, Hsks, %he, Hs, Hcap⟩
    · iframe; iexact Hg
    subst he
    wp_auto
    ihave Hpub := hq.2 $$ [Hpks Hslr Hsfr]
    · iframe; ipureintro; exact Hpknn
    ihave Hsk := hp.2 $$ [Hsks Hskp Hpub Hst]
    · iframe; ipureintro; exact Hsknn
    iapply HΦ
    dsimp only [Except.bind]
    rw [List.nil_append]
    iframe
    ipureintro; rfl

/-- `wpSignStateful` with the spec's result named `res`, so that callers can
case on it before applying the triple. -/
theorem wpSignStateful_res (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (P : PrfMsgCode) (HM : HmacCode)
    (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (dq : DFrac) (hdq : ✓ dq) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (hss : skSeed.length = 16) (hsl : slRoot.length = 16)
    (index : w64) (height : w8) (eG : GoInterface) (heG : eG ≠ interface.nil)
    (hbal : st.Shape' = W8 1 → st.Depth'.toNat ≤ 64)
    (hin : FxmssNodeInRange st index.toNat height.toNat)
    (res : Except BtcLean.Shrincs.ShrincsError (List UInt8))
    (hres : statefulSign m c skSeed skPrf pkSeed slRoot sfRoot (decide (st.Shape' = W8 1))
      st.Depth'.toNat index.toNat height.toNat = res) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"signStateful"))
        (Val #msg)) (Val #ctx)) (Val #index)) (Val #height))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st ∗
        match res with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 x ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ }} := by
  have := wpSignStateful H M HS P HM hoff msg ctx m c dq hdq sk skSeed skPrf pkSeed slRoot sfRoot
    st hss hsl index height eG heG hbal hin
  rw [hres] at this
  exact this

end
end ShrincsGo
end Perennial
