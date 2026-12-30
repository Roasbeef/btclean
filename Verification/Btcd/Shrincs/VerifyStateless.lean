import Shrincs.Hypertree
import Shrincs.Fors
import Shrincs.VerifyParts
import Shrincs.MessageHash
import Shrincs.NewHasher

/-!
  # Stateless verification

  `verifyStateless(msg, sig, ctx, pk)` checks that the signature (without
  its indicator byte) has 5776 bytes, builds the bound message
  `[0, len(ctx)] ‖ ctx ‖ pk.sfRoot ‖ msg` as four slices, splits the
  signature into `R`, the FORS part and the hypertree part, recovers the
  FORS key and the hypertree root, and compares the root with `pk.slRoot`.
  This module proves it returns the spec's `slhDsaVerify (sfRoot ++ msg)`,
  on any signature slice. It passes the FORS and hypertree recoveries'
  hypotheses (`SliceU32Semantics`, `SliceToNodeContract`,
  `SliceToNodePtrContract`, `SliceToBytesContract 560`) and `chainEndsState`
  through.

  Checked claims:
  - `slhDsaVerify_eq`: the spec's verification, for a 5776-byte signature,
    as the comparison of the climbed root with `slRoot`.
  - `publicKey_fields`: a public key's points-to is its three fields'.
  - `wpVerifyStateless`: `verifyStateless` returns `slhDsaVerify`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- For a 5776-byte signature, the spec's SLH-DSA verification compares with
`slRoot` the hypertree root climbed from the FORS key of the digest's
indexes. -/
theorem slhDsaVerify_eq (msg s c pkSeed slRoot : List UInt8) (hs : s.length = 5776) :
    BtcLean.Shrincs.slhDsaVerify msg s c pkSeed slRoot =
      (let dg := BtcLean.Shrincs.slhDsaDigestMessage (BtcLean.Shrincs.slice s 0 16) pkSeed slRoot
          (BtcLean.Shrincs.contextPrefix c ++ msg)
       BtcLean.Shrincs.hypertreeVerifyLoop (BtcLean.Shrincs.slice s 2256 5776) pkSeed 0 5
          (BtcLean.Shrincs.forsPubkeyFromSig (BtcLean.Shrincs.slice s 16 2256) dg.1 pkSeed 0 dg.2.1
            dg.2.2) dg.2.1 dg.2.2 == slRoot) := by
  have h1 : BtcLean.Shrincs.sphxSignatureSize = 5776 := by decide
  have h2 : BtcLean.Shrincs.forsSignatureSize = 2240 := by decide
  have h3 : BtcLean.Shrincs.sphxLayerCount = 5 := by decide
  simp only [BtcLean.Shrincs.slhDsaVerify, h1, h2, hs, ne_eq, not_true_eq_false, ↓reduceIte,
    BtcLean.Shrincs.hypertreeVerify, h3]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The public key whose three 16-byte fields hold `pkSeed`, `slRoot` and
`sfRoot`. -/
noncomputable def publicKeyOf (pkSeed slRoot sfRoot : List UInt8) : PublicKey :=
  PublicKey.mk (array.mk 16 (ofU8 pkSeed)) (array.mk 16 (ofU8 slRoot))
    (array.mk 16 (ofU8 sfRoot))

/-- A public key's points-to is its three fields' points-tos. -/
theorem publicKey_fields (K : ShrincsCode) (l : Loc) (v : PublicKey) (dq : DFrac) :
    (l ↦{dq} v : IProp GF) ⊣⊢
      (structFieldRef PublicKey go!"pkSeed" l ↦{dq} v.pkSeed' ∗
        structFieldRef PublicKey go!"slRoot" l ↦{dq} v.slRoot' ∗
        structFieldRef PublicKey go!"sfRoot" l ↦{dq} v.sfRoot' ∗ ⌜l ≠ null⌝) := by
  have := K.node_type; have := K.publicKey_type
  rw [typedPointsto_unseal_eq]
  simp only [typedPointstoDef]
  constructor
  · iintro ⟨⟨Ha, Hb, Hc, -⟩, %Hn⟩
    iframe
    ipureintro; exact Hn
  · iintro ⟨Ha, Hb, Hc, %Hn⟩
    isplitl
    · iframe
    · ipureintro; exact Hn

/-- **`verifyStateless` is the spec's SLH-DSA verification of `sfRoot ‖ msg`.**
For a message, signature and context slice holding `m`, `s` and `c`, and a
public key whose fields hold `pkSeed`, `slRoot` and a 16-byte `sfRoot`, with
`chainEnds` holding 35 fifteens, `verifyStateless(msg, sig, ctx, pk)` returns
`slhDsaVerify (sfRoot ++ m) s c pkSeed slRoot` and gives every input back.
The message, context and key are held at one valid fraction `dq`, which the
four-slice message the hash reads is built at. -/
theorem wpVerifyStateless (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HC : SliceToNodeContract (GF := GF))
    (HP : SliceToNodePtrContract (GF := GF)) (HA : SliceToBytesContract (GF := GF) 560)
    (HE : ArrayEqSemantics)
    (msg sig ctx : GoSlice) (m s c : List UInt8) (ds dq : DFrac) (hdq : ✓ dq) (pk : Loc)
    (pkSeed slRoot sfRoot : List UInt8) (hsf : sfRoot.length = 16) :
    {{ (sha256Pkg ∗ chainEndsState ∗ msg ↦*{dq} ofU8 m ∗ sig ↦*{ds} ofU8 s ∗ ctx ↦*{dq} ofU8 c ∗
        pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot : IProp GF) }}
      (App (App (App (App (Val (@! verifyStateless)) (Val #msg)) (Val #sig)) (Val #ctx))
        (Val #pk))
    {{ RET #(BtcLean.Shrincs.slhDsaVerify (sfRoot ++ m) s c pkSeed slRoot);
        msg ↦*{dq} ofU8 m ∗ sig ↦*{ds} ofU8 s ∗ ctx ↦*{dq} ofU8 c ∗
        pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type; have := K.publicKey_type
  have := K.verifyStateless_unfold
  have := HS.low; have := HS.high
  wp_start as ⟨#Hce, Hm, Hs, Hc, Hpk⟩
  ihave %Hsl := ownSlice_len $$ Hs
  ihave %Hsw := ownSlice_wf $$ Hs
  wp_auto
  have hslen : s.length = (sint.Z sig.len).toNat := by simpa [ofU8] using Hsl.1
  have hsz : BtcLean.Shrincs.sphxSignatureSize = 5776 := by decide
  by_cases hlen : s.length = 5776
  swap
  · have hne : ¬ sig.len = W64 5776 := by
      intro h; apply hlen; rw [hslen, h]; rfl
    simp only [hne, decide_false, Bool.not_false]
    wp_auto
    have hv : BtcLean.Shrincs.slhDsaVerify (sfRoot ++ m) s c pkSeed slRoot = false := by
      simp only [BtcLean.Shrincs.slhDsaVerify, hsz, hlen, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [hv]
    iapply HΦ; iframe
  have heq : sig.len = W64 5776 := by
    apply BitVec.eq_of_toInt_eq
    have : sint.Z sig.len = 5776 := by omega
    exact this
  simp only [heq, _root_.decide_true, Bool.not_true]
  wp_auto
  wp_apply wpContextPrefix K ctx as %cp Hcp
  imod ownSlice_update_to_dfrac dq _ _ hdq $$ Hcp with Hcp
  have hf := (publicKey_fields K pk (publicKeyOf pkSeed slRoot sfRoot) dq)
  rw [show (publicKeyOf pkSeed slRoot sfRoot).pkSeed' = array.mk 16 (ofU8 pkSeed) from rfl,
    show (publicKeyOf pkSeed slRoot sfRoot).slRoot' = array.mk 16 (ofU8 slRoot) from rfl,
    show (publicKeyOf pkSeed slRoot sfRoot).sfRoot' = array.mk 16 (ofU8 sfRoot) from rfl] at hf
  icases hf.1 $$ Hpk with ⟨Hpks, Hslr, Hsfr, %Hpknn⟩
  have wsf := array_window (V := w8) (GF := GF) (structFieldRef PublicKey go!"sfRoot" pk) 16 0 16
    (ofU8 sfRoot) dq (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wsf
  icases wsf $$ Hsfr with ⟨Hsfs, Hsfw⟩
  rw [show sint.Z (W64 0) = 0 from rfl]
  wp_apply wp_slice_literal [cp, ctx,
    slice.mk (arrayIndexRef w8 0 (structFieldRef PublicKey go!"sfRoot" pk)) (W64 16 - W64 0)
      (W64 16 - W64 0), msg]
  isplitr
  · ipureintro; rfl
  iintro %ms ⟨Hms, -⟩
  wp_auto
  have hlenZ : sint.Z sig.len = 5776 := by omega
  have h0 : sint.Z (W64 0) = 0 := rfl
  have h16 : sint.Z (W64 16) = 16 := rfl
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 16) ∧
      sint.Z (W64 16) ≤ sint.Z sig.cap := by
    rw [h0, h16]; omega
  simp only [hb, _root_.and_self, ↓reduceIte]
  have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 0) (W64 16) sig ds (ofU8 s)
    ⟨by rw [h0], by rw [h0, h16]; omega, by rw [h16]; omega⟩
  rw [show sint.nat (W64 0) = 0 from rfl, show sint.nat (W64 16) = 16 from rfl,
    subslice_ofU8] at hsplit
  icases hsplit.1 $$ Hs with ⟨S1, S2, S3⟩
  have hr16 : (BtcLean.Shrincs.slice s 0 16).length = 16 := by
    simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop]; omega
  wp_apply HC _ (ofU8 (BtcLean.Shrincs.slice s 0 16)) ds (by simp [ofU8, hr16]) $$ [S2] as S2
  · iframe
  ihave Hs := hsplit.2 $$ [S1 S2 S3]
  · iframe
  have h2256 : sint.Z (W64 2256) = 2256 := rfl
  have hb2 : 0 ≤ sint.Z (W64 16) ∧ sint.Z (W64 16) ≤ sint.Z (W64 2256) ∧
      sint.Z (W64 2256) ≤ sint.Z sig.cap := by
    rw [h16, h2256]; omega
  simp only [hb2, _root_.and_self, ↓reduceIte]
  wp_auto
  have hb3 : 0 ≤ sint.Z (W64 2256) ∧ sint.Z (W64 2256) ≤ sint.Z sig.len ∧
      sint.Z sig.len ≤ sint.Z sig.cap := by
    rw [h2256]; omega
  simp only [hb3, _root_.and_self, ↓reduceIte]
  wp_auto
  have HD := digestMessageContract_of (GF := GF) K H.sha H.generic H.record
  wp_apply HD r_ptr _ _ (BtcLean.Shrincs.slice s 0 16) pkSeed slRoot (DFrac.own 1) dq dq _
    [cp, ctx, slice.mk (arrayIndexRef w8 0 (structFieldRef PublicKey go!"sfRoot" pk))
      (W64 16 - W64 0) (W64 16 - W64 0), msg]
    [[W8 0, W8 (sint.Z ctx.len)], ofU8 c, List.take 16 (ofU8 sfRoot), ofU8 m] (DFrac.own 1) dq
    rfl $$ [r Hpks Hslr Hms Hcp Hc Hsfs Hm] as ⟨r, Hpks, Hslr, Hms, Hlist⟩
  · iframe
    simp only [List.zip_cons_cons, List.zip_nil_right]
    iframe
    iapply BigSepL.bigSepL_nil.2
    itrivial
  set dmsg := TxscriptCrypto.toU8 [[W8 0, W8 (sint.Z ctx.len)], ofU8 c, List.take 16 (ofU8 sfRoot),
    ofU8 m].flatten with hdmsg
  set HM := BtcLean.Shrincs.hMsgSl (BtcLean.Shrincs.slice s 0 16) pkSeed slRoot dmsg with hHM
  set FD := List.take BtcLean.Shrincs.forsDigestSize HM with hFD
  set TR := BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice HM BtcLean.Shrincs.forsDigestSize
    (BtcLean.Shrincs.forsDigestSize + BtcLean.Shrincs.sphxDigestTreeIndexSize)) %
      2 ^ BtcLean.Shrincs.sphxTreeIndexBits with hTR
  set LF := BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice HM
    (BtcLean.Shrincs.forsDigestSize + BtcLean.Shrincs.sphxDigestTreeIndexSize)
    BtcLean.Shrincs.sphxDigestPrefixSize) % 2 ^ BtcLean.Shrincs.sphxXmssHeight with hLF
  wp_apply wpNewHasher K H.sha H.generic M _ pkSeed dq $$ [Hpkg Hpks] as %t ⟨Hpks, Hr⟩
  · iframe
  have hfd : FD.length = 17 := by
    have : BtcLean.Shrincs.forsDigestSize = 17 := by decide
    simp [hFD, hHM, BtcLean.Shrincs.hMsgSl, BtcLean.Sha256.sha256_length, this]
  have wfd := array_window (V := w8) (GF := GF) forsDigest_ptr 17 0 17 (ofU8 FD)
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wfd
  icases wfd $$ forsDigest with ⟨Hfds, Hfdw⟩
  rw [List.take_of_length_le (by simp [ofU8, hfd] : (ofU8 FD).length ≤ 17)]
  have hsplit2 := ownSlice_slice (GF := GF) (V := w8) (W64 16) (W64 2256) sig ds (ofU8 s)
    ⟨by rw [h16]; omega, by rw [h16, h2256]; omega, by rw [h2256]; omega⟩
  rw [show sint.nat (W64 16) = 16 from rfl, show sint.nat (W64 2256) = 2256 from rfl,
    subslice_ofU8] at hsplit2
  icases hsplit2.1 $$ Hs with ⟨F1, F2, F3⟩
  have hfs : (BtcLean.Shrincs.slice s 16 2256).length = 2240 := by
    simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop]; omega
  rw [show sint.Z (W64 0) = 0 from rfl]
  wp_apply wpForsPubKeyFromSig marshaledSha256 H HC HP t pkSeed _ _ ds _ FD (DFrac.own 1) (W8 0)
    (BitVec.ofNat 64 TR) (BitVec.ofNat 32 LF) hfs $$ [Hpkg Hr F2 Hfds] as ⟨Hr, F2, Hfds⟩
  · iframe
  ihave Hs := hsplit2.2 $$ [F1 F2 F3]
  · iframe
  have hsplit3 := ownSlice_slice (GF := GF) (V := w8) (W64 2256) sig.len sig ds (ofU8 s)
    ⟨by rw [h2256]; omega, by rw [h2256]; omega, le_refl _⟩
  rw [show sint.nat (W64 2256) = 2256 from rfl, show sint.nat sig.len = 5776 by
    simp only [sint.nat, hlenZ]; rfl, subslice_ofU8] at hsplit3
  icases hsplit3.1 $$ Hs with ⟨G1, G2, G3⟩
  have hhs : (BtcLean.Shrincs.slice s 2256 5776).length = 3520 := by
    simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop]; omega
  set FP := BtcLean.Shrincs.forsPubkeyFromSig (BtcLean.Shrincs.slice s 16 2256) FD pkSeed
    (W8 0 : w8).toNat (BitVec.ofNat 64 TR).toNat (BitVec.ofNat 32 LF).toNat with hFP
  have hFPlen : FP.length = 16 := by
    simp [hFP, BtcLean.Shrincs.forsPubkeyFromSig, BtcLean.Shrincs.tK,
      BtcLean.Sha256.sha256_length]
  wp_apply wpHypertreeRoot marshaledSha256 H HS HC HP HA t pkSeed forsPK_ptr FP (DFrac.own 1) _ _
    ds (BitVec.ofNat 64 TR) (BitVec.ofNat 32 LF) hhs hFPlen $$ [Hpkg Hr G2 forsPK]
    as ⟨Hr, G2, HfP⟩
  · iframe; iexact Hce
  have hE := HE
  unfold ArrayEqSemantics at hE
  wp_auto
  ihave Hs := hsplit3.2 $$ [G1 G2 G3]
  · iframe
  icases Hlist with ⟨Hcp, Hc, Hsfs, Hm, -⟩
  ihave Hsfr := Hsfw $$ %(List.take 16 (ofU8 sfRoot)) %(by simp [ofU8, hsf]) Hsfs
  rw [List.take_append_drop]
  ihave Hpk := hf.2 $$ [Hpks Hslr Hsfr]
  · iframe; ipureintro; exact Hpknn
  ihave %Hcl := ownSlice_len $$ Hc
  have hcl : sint.Z ctx.len = c.length := by
    have h1 : (ofU8 c).length = (sint.Z ctx.len).toNat := Hcl.1
    simp only [ofU8, List.length_map] at h1
    have h2 : 0 ≤ sint.Z ctx.len := Hcl.2
    omega
  have hTR : TR < 2 ^ 64 := by
    have : 2 ^ BtcLean.Shrincs.sphxTreeIndexBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num)
      (by decide)
    have := Nat.mod_lt (BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice HM
      BtcLean.Shrincs.forsDigestSize (BtcLean.Shrincs.forsDigestSize +
        BtcLean.Shrincs.sphxDigestTreeIndexSize)))
      (Nat.two_pow_pos BtcLean.Shrincs.sphxTreeIndexBits)
    omega
  have hLF : LF < 2 ^ 32 := by
    have : 2 ^ BtcLean.Shrincs.sphxXmssHeight ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num)
      (by decide)
    have := Nat.mod_lt (BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice HM
      (BtcLean.Shrincs.forsDigestSize + BtcLean.Shrincs.sphxDigestTreeIndexSize)
      BtcLean.Shrincs.sphxDigestPrefixSize)) (Nat.two_pow_pos BtcLean.Shrincs.sphxXmssHeight)
    omega
  have hspec : BtcLean.Shrincs.slhDsaVerify (sfRoot ++ m) s c pkSeed slRoot =
      decide ((array.mk 16 (ofU8 (BtcLean.Shrincs.hypertreeVerifyLoop
        (BtcLean.Shrincs.slice s 2256 5776) pkSeed 0 5 FP (BitVec.ofNat 64 TR).toNat
        (BitVec.ofNat 32 LF).toNat)) : GoArray w8 16) = array.mk 16 (ofU8 slRoot)) := by
    rw [node_eq_decide, slhDsaVerify_eq _ _ _ _ _ hlen, ← boundMessage_eq _ c sfRoot m hcl hsf]
    simp only [hFP, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTR, Nat.mod_eq_of_lt hLF]
    rfl
  rw [← hspec]
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
