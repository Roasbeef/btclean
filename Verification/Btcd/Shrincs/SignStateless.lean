import Shrincs.TreeSign
import Shrincs.VerifyStateless
import Shrincs.PrfMsg
import Shrincs.GenerateKey

/-!
  # Stateless signing

  `sk.signStateless(msg, ctx, auxRand)` builds the bound message
  `[0, len(ctx)] ‖ ctx ‖ sfRoot ‖ msg` as four slices, takes the randomizer
  `R = prfMsgSL(skPRF, optRand, m)` with `optRand` the auxiliary randomness
  when it is non-nil and `pkSeed` otherwise, splits `H_msg_sl` into the FORS
  digest and the tree and leaf indices, and appends to `[255] ‖ R` the FORS
  signature and the hypertree signature of the FORS key recovered from it.
  This module proves the result is the spec's `0xFF ‖ slhDsaSign (sfRoot ++
  msg)`, the stateless branch of `shrincsSign`.

  The message, context and key are held at one valid fraction `dq`, which the
  four-slice message is built at, as in `wpVerifyStateless`. The randomness
  pointer is described by `auxRep`. The triple holds for every context
  length; `Sign` rejects contexts longer than 255 bytes before calling it.

  Checked claims:
  - `auxRep_eq`: the unfolding of `auxRep`.
  - `wpSignStateless`: `signStateless` returns `0xFF ‖ slhDsaSign (sfRoot ++
    msg) ctx skSeed skPrf pkSeed slRoot aux`.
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

/-- The Go private key whose fields hold `skSeed`, `skPrf`, the public key
`(pkSeed, slRoot, sfRoot)` and the structure `st`. -/
noncomputable def privateKeyMk (skSeed skPrf pkSeed slRoot sfRoot : List UInt8)
    (st : Structure) : PrivateKey :=
  PrivateKey.mk (array.mk 16 (ofU8 skSeed)) (array.mk 16 (ofU8 skPrf))
    (publicKeyOf pkSeed slRoot sfRoot) st

/-- The auxiliary randomness pointer `ap` that `signStateless` takes: nil for
`none`, and a non-nil pointer to a 16-byte array holding `a` for `some a`. -/
noncomputable def auxRep (ap : Loc) (aux : Option (List UInt8)) (da : DFrac) : IProp GF :=
  iprop(⌜ap = null ∧ aux = none⌝ ∨ ∃ a, ⌜ap ≠ null ∧ aux = some a ∧ a.length = 16⌝ ∗
    ap ↦{da} (array.mk 16 (ofU8 a) : GoArray w8 16))

/-- The auxiliary randomness pointer is nil with no randomness, or a non-nil
pointer to the 16 bytes of `a` with randomness `some a`. -/
theorem auxRep_eq (ap : Loc) (aux : Option (List UInt8)) (da : DFrac) :
    auxRep (GF := GF) ap aux da ⊣⊢ iprop(⌜ap = null ∧ aux = none⌝ ∨ ∃ a,
      ⌜ap ≠ null ∧ aux = some a ∧ a.length = 16⌝ ∗
        ap ↦{da} (array.mk 16 (ofU8 a) : GoArray w8 16)) := .rfl

/-- For a message and context slice holding `m` and `c`, a private key whose
fields hold `skSeed`, `skPrf`, `pkSeed`, `slRoot` and `sfRoot`, and an
auxiliary randomness pointer described by `aux`,
`sk.signStateless(msg, ctx, ap)` returns a fresh slice holding
`toBytesBE 1 255 ++ slhDsaSign (sfRoot ++ m) c skSeed skPrf pkSeed slRoot aux`
and gives every input back. -/
theorem wpSignStateless (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HC : SliceToNodeContract (GF := GF))
    (P : PrfMsgCode) (HM : HmacCode) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (dq : DFrac) (hdq : ✓ dq) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (hss : skSeed.length = 16) (hsf : sfRoot.length = 16) (ap : Loc) (aux : Option (List UInt8))
    (da : DFrac) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st ∗ auxRep ap aux da : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"signStateless"))
        (Val #msg)) (Val #ctx)) (Val #ap))
    {{ (s' : GoSlice), RET #s'; s' ↦* ofU8 (BtcLean.Shrincs.toBytesBE 1 255 ++
          BtcLean.Shrincs.slhDsaSign (sfRoot ++ m) c skSeed skPrf pkSeed slRoot aux) ∗
        ownSliceCap w8 s' (DFrac.own 1) ∗
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st ∗ auxRep ap aux da }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type; have := K.publicKey_type
  have := K.privateKey_type; have := K.structure_type; have := K.shape_type
  have := HS.low; have := HS.high
  iintro %Φ ⟨#Hpkg, #Hfips, Hm, Hc, Hsk, Ha⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpContextPrefix K ctx as %cp Hcp
  imod ownSlice_update_to_dfrac dq _ _ hdq $$ Hcp with Hcp
  icases (privateKey_fields K _ _ _).1 $$ Hsk with ⟨Hsks, Hskp, Hpub, Hst, %Hsknn⟩
  icases (publicKey_fields K _ _ _).1 $$ Hpub with ⟨Hpks, Hslr, Hsfr, %Hpknn⟩
  simp only [privateKeyMk, publicKeyOf]
  have wsf := array_window (V := w8) (GF := GF)
    (structFieldRef PublicKey go!"sfRoot" (structFieldRef PrivateKey go!"pub" sk)) 16 0 16
    (ofU8 sfRoot) dq (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wsf
  icases wsf $$ Hsfr with ⟨Hsfs, Hsfw⟩
  rw [show sint.Z (W64 0) = 0 from rfl]
  wp_apply wp_slice_literal [cp, ctx,
    slice.mk (arrayIndexRef w8 0 (structFieldRef PublicKey go!"sfRoot"
      (structFieldRef PrivateKey go!"pub" sk))) (W64 16 - W64 0) (W64 16 - W64 0), msg]
  isplitr
  · ipureintro; rfl
  iintro %ms ⟨Hms, -⟩
  wp_auto
  set sfs := slice.mk (arrayIndexRef w8 0 (structFieldRef PublicKey go!"sfRoot"
    (structFieldRef PrivateKey go!"pub" sk))) (W64 16 - W64 0) (W64 16 - W64 0) with hsfs
  set MS := [[W8 0, W8 (sint.Z ctx.len)], ofU8 c, List.take 16 (ofU8 sfRoot), ofU8 m] with hMS
  ihave Hlist : iprop([∗list] p ∈ [cp, ctx, sfs, msg].zip MS, p.1 ↦*{dq} p.2)
    $$ [Hcp Hc Hsfs Hm]
  · simp only [hMS, List.zip_cons_cons, List.zip_nil_right]
    iframe
    iapply BigSepL.bigSepL_nil.2
    itrivial
  icases (auxRep_eq _ _ _).1 $$ Ha with (%Hn | ⟨%a, %Ha', Hap⟩)
  on_goal 1 =>
    obtain ⟨rfl, haux⟩ := Hn
    simp only [_root_.decide_true, Bool.not_true]
    wp_auto
    wp_apply wpPrfMsgSL K P HM H.sha H.generic H.record hoff _ _ skPrf pkSeed dq dq _
      [cp, ctx, sfs, msg] MS (DFrac.own 1) dq rfl $$ [Hpkg Hfips Hskp Hpks Hms Hlist]
      as ⟨Hskp, Hpks, Hms, Hlist⟩
    · iframe
    rw [show BtcLean.Shrincs.prfMsgSl skPrf pkSeed (toU8 MS.flatten) =
      BtcLean.Shrincs.prfMsgSl skPrf (aux.getD pkSeed) (toU8 MS.flatten) by rw [haux]; rfl]
    ihave Ha : iprop(auxRep null aux da) $$ []
    · iapply (auxRep_eq _ _ _).2; ileft; ipureintro; exact ⟨rfl, haux⟩
  on_goal 2 =>
    obtain ⟨hapn, haux, hal⟩ := Ha'
    simp only [hapn, decide_false, Bool.not_false]
    wp_auto
    wp_apply wpPrfMsgSL K P HM H.sha H.generic H.record hoff _ _ skPrf a dq da _
      [cp, ctx, sfs, msg] MS (DFrac.own 1) dq rfl $$ [Hpkg Hfips Hskp Hap Hms Hlist]
      as ⟨Hskp, Hap, Hms, Hlist⟩
    · iframe
    rw [show BtcLean.Shrincs.prfMsgSl skPrf a (toU8 MS.flatten) =
      BtcLean.Shrincs.prfMsgSl skPrf (aux.getD pkSeed) (toU8 MS.flatten) by rw [haux]; rfl]
    ihave Ha : iprop(auxRep ap aux da) $$ [Hap]
    · iapply (auxRep_eq _ _ _).2; iright; iexists a; iframe; ipureintro; exact ⟨hapn, haux, hal⟩
  all_goals
    set R := BtcLean.Shrincs.prfMsgSl skPrf (aux.getD pkSeed) (toU8 MS.flatten) with hR
    have hRl : R.length = 16 := BtcLean.Shrincs.prfMsgSl_length ..
    have HD := digestMessageContract_of (GF := GF) K H.sha H.generic H.record
    wp_apply HD r_ptr _ _ R pkSeed slRoot (DFrac.own 1) dq dq _ [cp, ctx, sfs, msg] MS
      (DFrac.own 1) dq rfl $$ [r Hpks Hslr Hms Hlist] as ⟨r, Hpks, Hslr, Hms, Hlist⟩
    · iframe
    wp_apply wpNewHasher K H.sha H.generic M _ pkSeed dq $$ [Hpkg Hpks] as %t ⟨Hpks, Hr⟩
    · iframe
    wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 5777) (by decide) as %s0 ⟨Hs, Hcap, -⟩
    wp_apply wp_slice_literal (V := w8) (ofU8 (BtcLean.Shrincs.toBytesBE 1 255))
    isplitr
    · ipureintro; rfl
    iintro %p ⟨Hp, Hpc⟩
    wp_auto
    wp_apply wp_slice_append (V := w8) s0 (ofU8 []) _ _ (DFrac.own 1) $$ [Hs Hcap Hp]
      as %s1 ⟨Hs, Hcap, -⟩
    · iframe
    rw [← List.map_append]
    wp_apply wpAppendNode _ _ r_ptr R (DFrac.own 1) hRl $$ [Hs Hcap r] as %s2 ⟨Hs, Hcap, r⟩
    · iframe
    wp_auto
    set HMv := BtcLean.Shrincs.hMsgSl R pkSeed slRoot (toU8 MS.flatten) with hHMv
    set FD := List.take BtcLean.Shrincs.forsDigestSize HMv with hFD
    set TR := BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice HMv
      BtcLean.Shrincs.forsDigestSize
      (BtcLean.Shrincs.forsDigestSize + BtcLean.Shrincs.sphxDigestTreeIndexSize)) %
        2 ^ BtcLean.Shrincs.sphxTreeIndexBits with hTR
    set LF := BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice HMv
      (BtcLean.Shrincs.forsDigestSize + BtcLean.Shrincs.sphxDigestTreeIndexSize)
      BtcLean.Shrincs.sphxDigestPrefixSize) % 2 ^ BtcLean.Shrincs.sphxXmssHeight with hLF
    have hfd : FD.length = 17 := by
      have : BtcLean.Shrincs.forsDigestSize = 17 := by decide
      simp [hFD, hHMv, BtcLean.Shrincs.hMsgSl, BtcLean.Sha256.sha256_length, this]
    have wfd := array_window (V := w8) (GF := GF) forsDigest_ptr 17 0 17 (ofU8 FD)
      (DFrac.own 1) (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
      List.nil_append] at wfd
    icases wfd $$ forsDigest with ⟨Hfds, Hfdw⟩
    rw [List.take_of_length_le (by simp [ofU8, hfd] : (ofU8 FD).length ≤ 17)]
    rw [show sint.Z (W64 0) = 0 from rfl]
    ihave %Hl0 := ownSlice_len $$ Hs
    wp_apply wpForsSign marshaledSha256 H HS t pkSeed s2 _ _ FD (DFrac.own 1) _ skSeed dq
      (W8 0) (BitVec.ofNat 64 TR) (BitVec.ofNat 32 LF) hss $$ [Hpkg Hr Hs Hcap Hfds Hsks]
      as %s3 ⟨Hs, Hcap, Hr, Hfds, Hsks⟩
    · iframe
    set pre := [] ++ BtcLean.Shrincs.toBytesBE 1 255 ++ R with hpre
    set x := BtcLean.Shrincs.forsSign FD skSeed pkSeed 0
      (BitVec.ofNat 64 TR).toNat (BitVec.ofNat 32 LF).toNat with hx
    have hxl : x.length = 2240 := by rw [hx, BtcLean.Shrincs.forsSign_length]; decide
    ihave %Hl1 := ownSlice_len $$ Hs
    ihave %Hcw := ownSliceCap_wf $$ Hcap
    have hl0 : (pre.length : Int) = sint.Z s2.len := by
      have e : (ofU8 pre).length = pre.length := by simp [ofU8]
      have h1 : pre.length = (sint.Z s2.len).toNat := e ▸ Hl0.1
      have := Hl0.2; omega
    have hl1 : (pre.length + 2240 : Int) = sint.Z s3.len := by
      have e : (ofU8 (pre ++ x)).length = pre.length + 2240 := by
        simp [ofU8, hxl]
      have h1 : pre.length + 2240 = (sint.Z s3.len).toNat := e ▸ Hl1.1
      have := Hl1.2; omega
    have hb : 0 ≤ sint.Z s2.len ∧ sint.Z s2.len ≤ sint.Z s3.len ∧ sint.Z s3.len ≤ sint.Z s3.cap :=
      ⟨by omega, by omega, Hcw.2⟩
    wp_auto
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_auto
    have hsplit := ownSlice_slice (GF := GF) (V := w8) s2.len s3.len s3 (DFrac.own 1)
      (ofU8 (pre ++ x)) ⟨by omega, by omega, by omega⟩
    have hn0 : sint.nat s2.len = pre.length := by
      change (sint.Z s2.len).toNat = _; omega
    have hn1 : sint.nat s3.len = pre.length + 2240 := by
      change (sint.Z s3.len).toNat = _; omega
    have hsub : BtcLean.Shrincs.slice (pre ++ x) pre.length (pre.length + 2240) = x := by
      simp only [BtcLean.Shrincs.slice, List.drop_left, Nat.add_sub_cancel_left]
      exact List.take_of_length_le (by omega)
    rw [hn0, hn1, subslice_ofU8, hsub] at hsplit
    icases hsplit.1 $$ Hs with ⟨S1, S2, S3⟩
    wp_apply wpForsPubKeyFromSig marshaledSha256 H HS HC t pkSeed _ x (DFrac.own 1) _ FD
      (DFrac.own 1) (W8 0) (BitVec.ofNat 64 TR) (BitVec.ofNat 32 LF) hxl $$ [Hpkg Hr S2 Hfds]
      as ⟨Hr, S2, Hfds⟩
    · iframe
    ihave Hs := hsplit.2 $$ [S1 S2 S3]
    · iframe
    set FP := BtcLean.Shrincs.forsPubkeyFromSig x FD pkSeed (W8 0 : w8).toNat
      (BitVec.ofNat 64 TR).toNat (BitVec.ofNat 32 LF).toNat with hFP
    have hFPlen : FP.length = 16 := by
      simp [hFP, BtcLean.Shrincs.forsPubkeyFromSig, BtcLean.Shrincs.tK,
        BtcLean.Sha256.sha256_length]
    wp_apply wpHypertreeSign marshaledSha256 H HS HC t pkSeed s3 (pre ++ x) forsPK_ptr FP
      (DFrac.own 1) _ skSeed dq (BitVec.ofNat 64 TR) (BitVec.ofNat 32 LF) hFPlen hss
      $$ [Hpkg Hr Hs Hcap forsPK Hsks] as %s4 ⟨Hs, Hcap, Hr, HfP, Hsks⟩
    · iframe
    simp only [hMS, List.zip_cons_cons, List.zip_nil_right]
    icases Hlist with ⟨Hcp, Hc, Hsfs, Hm, -⟩
    ihave Hsfr := Hsfw $$ %(List.take 16 (ofU8 sfRoot)) %(by simp [ofU8, hsf]) Hsfs
    rw [List.take_append_drop]
    have hp := publicKey_fields (GF := GF) K (structFieldRef PrivateKey go!"pub" sk)
      (publicKeyOf pkSeed slRoot sfRoot) dq
    simp only [publicKeyOf] at hp
    ihave Hpub := hp.2 $$ [Hpks Hslr Hsfr]
    · iframe; ipureintro; exact Hpknn
    have hq := privateKey_fields (GF := GF) K sk
      (privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st) dq
    simp only [privateKeyMk, publicKeyOf] at hq
    ihave Hsk := hq.2 $$ [Hsks Hskp Hpub Hst]
    · iframe; ipureintro; exact Hsknn
    ihave %Hcl := ownSlice_len $$ Hc
    have hcl : sint.Z ctx.len = c.length := by
      have h1 : (ofU8 c).length = (sint.Z ctx.len).toNat := Hcl.1
      simp only [ofU8, List.length_map] at h1
      have h2 : 0 ≤ sint.Z ctx.len := Hcl.2
      omega
    have hTRlt : TR < 2 ^ 64 := by
      have : 2 ^ BtcLean.Shrincs.sphxTreeIndexBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num)
        (by decide)
      have := Nat.mod_lt (BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice HMv
        BtcLean.Shrincs.forsDigestSize (BtcLean.Shrincs.forsDigestSize +
          BtcLean.Shrincs.sphxDigestTreeIndexSize)))
        (Nat.two_pow_pos BtcLean.Shrincs.sphxTreeIndexBits)
      omega
    have hLFlt : LF < 2 ^ 32 := by
      have : 2 ^ BtcLean.Shrincs.sphxXmssHeight ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num)
        (by decide)
      have := Nat.mod_lt (BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice HMv
        (BtcLean.Shrincs.forsDigestSize + BtcLean.Shrincs.sphxDigestTreeIndexSize)
        BtcLean.Shrincs.sphxDigestPrefixSize)) (Nat.two_pow_pos BtcLean.Shrincs.sphxXmssHeight)
      omega
    have hbm : toU8 MS.flatten = BtcLean.Shrincs.contextPrefix c ++ (sfRoot ++ m) :=
      boundMessage_eq _ c sfRoot m hcl hsf
    have hspec : BtcLean.Shrincs.toBytesBE 1 255 ++
        BtcLean.Shrincs.slhDsaSign (sfRoot ++ m) c skSeed skPrf pkSeed slRoot aux =
        pre ++ x ++ BtcLean.Shrincs.hypertreeSign FP skSeed pkSeed (BitVec.ofNat 64 TR).toNat
          (BitVec.ofNat 32 LF).toNat := by
      simp only [hpre, hx, hFP]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTRlt, Nat.mod_eq_of_lt hLFlt]
      simp only [hFD, hHMv, hR, hTR, hLF, hbm, show (W8 0 : w8).toNat = 0 from rfl,
        BtcLean.Shrincs.slhDsaSign, List.nil_append, List.append_assoc,
        BtcLean.Shrincs.slhDsaDigestMessage]
    rw [hspec]
    iapply HΦ
    iframe

end
end ShrincsGo
end Perennial
