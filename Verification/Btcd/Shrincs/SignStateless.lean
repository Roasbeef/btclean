import Shrincs.TopLayer
import Shrincs.KeySpec
import Shrincs.SigningRep
import Shrincs.SphxSign
import Shrincs.PrfMsg
import Shrincs.VerifyStateless

/-!
  # Stateless signing with the top-layer cache

  The signer binds the stateful root to the message, writes the marker
  and randomizer into the output, and fills the rest of the buffer in place.

  Checked claims:
  * `wpSignStateless` returns the bytes of the stateless branch and keeps
    the computed XMSS leaves with the private key.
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

/-- The signing key retains its optional node-cache pointer across calls. -/
noncomputable def signingKey (skSeed skPrf pkSeed slRoot sfRoot : List UInt8)
    (st : Structure) (once : sync.Once) (leaves : GoSlice) (cache : Loc) : PrivateKey :=
  { privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves with cache' := cache }

/-- For a message and context slice holding `m` and `c`, a private key whose
fields hold `skSeed`, `skPrf`, `pkSeed`, `slRoot` and `sfRoot`, and an
auxiliary randomness pointer described by `aux`,
`sk.signStateless(msg, ctx, ap)` returns a fresh slice holding
`toBytesBE 1 255 ++ slhDsaSign (sfRoot ++ m) c skSeed skPrf pkSeed slRoot aux`
and preserves the immutable inputs with a separate fraction for the top layer. -/
theorem wpSignStatelessSplit (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HP : SliceToNodePtrContract (GF := GF))
    (PL : ParLeavesContract (GF := GF) marshaledSha256) (O : OnceContract (GF := GF))
    (T : TreeCode) (C : KeyCode)
    (P : PrfMsgCode) (HM : HmacCode) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (dq dt : DFrac) (hdq : ✓ dq) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice) (hpk : pkSeed.length = 16)
    (hss : skSeed.length = 16) (hsf : sfRoot.length = 16) (ap : Loc) (aux : Option (List UInt8))
    (da : DFrac) (cache : Loc) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        signingRep sk (signingKey skSeed skPrf pkSeed slRoot sfRoot st once leaves cache) dq dt ∗
        topCache once leaves skSeed pkSeed dt ∗ auxRep ap aux da : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"signStateless"))
        (Val #msg)) (Val #ctx)) (Val #ap))
    {{ (s' : GoSlice), RET #s'; s' ↦* ofU8 (BtcLean.Shrincs.toBytesBE 1 255 ++
          BtcLean.Shrincs.slhDsaSign (sfRoot ++ m) c skSeed skPrf pkSeed slRoot aux) ∗
        ownSliceCap w8 s' (DFrac.own 1) ∗
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        auxRep ap aux da ∗ ∃ done xs,
          signingRep sk (signingKey skSeed skPrf pkSeed slRoot sfRoot st done xs cache) dq dt ∗
          topCache done xs skSeed pkSeed dt }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type; have := K.publicKey_type
  have := K.privateKey_type; have := K.structure_type; have := K.shape_type
  have := T.tree_type; have := T.treeKind_type; have := K.leafSecret_type; have := C.cache_type
  iintro %Φ ⟨#Hpkg, #Hfips, #Hstart, #Hend, Hm, Hc, Hsk, Htop, Ha⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpContextPrefix K ctx as %cp Hcp
  imod ownSlice_update_to_dfrac dq _ _ hdq $$ Hcp with Hcp
  icases (signingRep_fields K T C _ _ _ _).1 $$ Hsk with
    ⟨Hsks, Hskp, Hpub, Hst, Hleaf, Hcache, Honce, Hleaves, %Hsknn⟩
  icases (publicKey_fields K _ _ _).1 $$ Hpub with ⟨Hpks, Hslr, Hsfr, %Hpknn⟩
  simp only [signingKey, privateKeyMk, publicKeyOf]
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
    wp_apply (wp_slice_make2 (V := w8) (st := go.byte.SliceType) (t := go.byte) (W64 5777))
      as %sig ⟨Hs, Hcap⟩
    · ipureintro; decide
    ihave %Hlen := ownSlice_len $$ Hs
    ihave %Hwf := ownSlice_wf $$ Hs
    have hs : sint.Z sig.len = 5777 := by
      rw [List.length_replicate] at Hlen
      have hl : 5777 = (sint.Z sig.len).toNat := Hlen.1; omega
    have hcap : 5777 ≤ sint.Z sig.cap := hs ▸ Hwf.2
    have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sig.len := by
      rw [hs]; decide
    simp only [hb0]
    wp_apply wp_store_slice_index sig (sint.Z (W64 0)) _ (W8 255) $$ [Hs] with Hs
    · iframe; ipureintro; rw [List.length_replicate]; decide
    have hb1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z sig.len ∧
        sint.Z sig.len ≤ sint.Z sig.cap := by
      rw [hs]; exact ⟨by decide, by decide, hcap⟩
    simp only [hb1, _root_.and_self, ↓reduceIte]
    wp_auto
    have hsplit := ownSlice_split_all (GF := GF) (V := w8) (W64 1) sig (DFrac.own 1)
      ((List.replicate 5777 (zero_val w8)).set 0 (W8 255)) ⟨hb1.1, hb1.2.1⟩
    rw [show sint.nat (W64 1) = 1 from rfl, List.replicate_succ, List.set_cons_zero,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hsplit
    rw [List.replicate_succ (n := 5776), List.set_cons_zero]
    icases hsplit.1 $$ Hs with ⟨Hmark, Hbody⟩
    have wr := array_window (V := w8) (GF := GF) r_ptr 16 0 16 (ofU8 R)
      (DFrac.own 1) (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
      List.nil_append, List.take_of_length_le (show (ofU8 R).length ≤ 16 by simp [ofU8, hRl])] at wr
    icases wr $$ r with ⟨Hrs, Hrw⟩
    rw [show sint.Z (W64 0) = 0 from rfl]
    wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hbody Hrs] as %n ⟨-, Hbody, -⟩
    · iframe
    rw [List.length_replicate, List.take_of_length_le (show (ofU8 R).length ≤ 5776 by
      simp [ofU8, hRl]), show (ofU8 R).length = 16 by simp [ofU8, hRl], List.drop_replicate]
    have hb17 : 0 ≤ sint.Z (W64 17) ∧ sint.Z (W64 17) ≤ sint.Z sig.len ∧
        sint.Z sig.len ≤ sint.Z sig.cap := by
      rw [hs]; exact ⟨by decide, by decide, hcap⟩
    simp only [hb17, _root_.and_self, ↓reduceIte]
    wp_auto
    wp_apply wpTopLayerLeavesSplit H HP PL O sk skSeed pkSeed dq dt once leaves hss hpk
      $$ [Hsks Hpks Honce Hleaves Htop] as %xs %done ⟨Hsks, Hpks, Honce, Hleaves, %hd, Hxs⟩
    · iframe; iframe Hstart Hend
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
    have htl : TR < 2 ^ 36 := Nat.mod_lt _ (by decide)
    have hll : LF < 512 := Nat.mod_lt _ (by decide)
    have ht : (BitVec.ofNat 64 TR).toNat = TR := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hl : (BitVec.ofNat 32 LF).toNat = LF := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have splitBody := fun (bs : List w8) =>
      ownSlice_split (GF := GF) (V := w8) (W64 17) sig (DFrac.own 1) (ofU8 R ++ bs)
        (W64 1) sig.len ⟨by decide, by decide, hb17.2.1⟩
    have hrl : (ofU8 R).length = sint.nat (W64 17) - sint.nat (W64 1) := by
      rw [show (ofU8 R).length = 16 by simp [ofU8, hRl]]; rfl
    simp only [List.take_left' hrl, List.drop_left' hrl] at splitBody
    icases (splitBody _).1 $$ Hbody with ⟨Hnonce, Hsig⟩
    wp_apply wpSphxSign H M HS HP PL _ (List.replicate (5776 - 16) (zero_val w8))
      _ _ pkSeed skSeed dq dq _ FD (DFrac.own 1) (BitVec.ofNat 64 TR) (BitVec.ofNat 32 LF)
      xs dt (by rw [List.length_replicate]) hpk hss hfd
        (ht.trans_lt htl) (hl.trans_lt hll)
      $$ [Hsig Hpks Hsks Hfds Hxs] as ⟨Hsig, Hpks, Hsks, -, Hxs⟩
    · iframe; iframe Hstart Hend
    rw [ht, hl]
    let out := sphxSignature FD skSeed pkSeed TR LF
    ihave Hbody := (splitBody (ofU8 out)).2 $$ [Hnonce Hsig]
    · iframe
    have marker := ownSlice_split_all (GF := GF) (V := w8) (W64 1) sig (DFrac.own 1)
      (W8 255 :: (ofU8 R ++ ofU8 out)) ⟨hb1.1, hb1.2.1⟩
    rw [show sint.nat (W64 1) = 1 from rfl, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero] at marker
    ihave Hs := marker.2 $$ [Hmark Hbody]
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
    have hq := signingRep_fields (GF := GF) K T C sk
      (signingKey skSeed skPrf pkSeed slRoot sfRoot st done xs cache) dq dt
    simp only [signingKey, privateKeyMk, publicKeyOf] at hq
    ihave Hsk := hq.2 $$ [Hsks Hskp Hpub Hst Hleaf Hcache Honce Hleaves]
    · iframe; ipureintro; exact Hsknn
    ihave %Hcl := ownSlice_len $$ Hc
    have hcl : sint.Z ctx.len = c.length := by
      have h1 : (ofU8 c).length = (sint.Z ctx.len).toNat := Hcl.1
      simp only [ofU8, List.length_map] at h1
      have h2 : 0 ≤ sint.Z ctx.len := Hcl.2
      omega
    have hbm : toU8 MS.flatten = BtcLean.Shrincs.contextPrefix c ++ (sfRoot ++ m) :=
      boundMessage_eq _ c sfRoot m hcl hsf
    have hspec : ofU8 (BtcLean.Shrincs.toBytesBE 1 255 ++
        BtcLean.Shrincs.slhDsaSign (sfRoot ++ m) c skSeed skPrf pkSeed slRoot aux) =
        W8 255 :: (ofU8 R ++ ofU8 out) := by
      simp only [out, sphxSignature, hFD, hHMv, hR, hTR, hLF, hbm,
        BtcLean.Shrincs.slhDsaSign, List.append_assoc, BtcLean.Shrincs.slhDsaDigestMessage,
        ofU8, List.map_append]
      rfl
    rw [hspec]
    iapply HΦ
    iframe
    unfold topCache
    iright; iframe
    ipureintro; exact hd

/-- For a message and context slice holding `m` and `c`, a private key whose
fields hold `skSeed`, `skPrf`, `pkSeed`, `slRoot` and `sfRoot`, and an
auxiliary randomness pointer described by `aux`,
`sk.signStateless(msg, ctx, ap)` returns a fresh slice holding
`toBytesBE 1 255 ++ slhDsaSign (sfRoot ++ m) c skSeed skPrf pkSeed slRoot aux`
and gives every input back. -/
theorem wpSignStateless (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HS : SliceU32Semantics) (HP : SliceToNodePtrContract (GF := GF))
    (PL : ParLeavesContract (GF := GF) marshaledSha256) (O : OnceContract (GF := GF))
    (T : TreeCode) (C : KeyCode)
    (P : PrfMsgCode) (HM : HmacCode) (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (dq : DFrac) (hdq : ✓ dq) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice) (hpk : pkSeed.length = 16)
    (hss : skSeed.length = 16) (hsf : sfRoot.length = 16) (ap : Loc) (aux : Option (List UInt8))
    (da : DFrac) (cache : Loc) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} signingKey skSeed skPrf pkSeed slRoot sfRoot st once leaves cache ∗
        topCache once leaves skSeed pkSeed dq ∗ auxRep ap aux da : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"signStateless"))
        (Val #msg)) (Val #ctx)) (Val #ap))
    {{ (s' : GoSlice), RET #s'; s' ↦* ofU8 (BtcLean.Shrincs.toBytesBE 1 255 ++
          BtcLean.Shrincs.slhDsaSign (sfRoot ++ m) c skSeed skPrf pkSeed slRoot aux) ∗
        ownSliceCap w8 s' (DFrac.own 1) ∗
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        auxRep ap aux da ∗ ∃ done xs,
          sk ↦{dq} signingKey skSeed skPrf pkSeed slRoot sfRoot st done xs cache ∗
          topCache done xs skSeed pkSeed dq }} := by
  have step := wpSignStatelessSplit H M HS HP PL O T C P HM hoff msg ctx m c dq dq hdq sk
    skSeed skPrf pkSeed slRoot sfRoot st once leaves hpk hss hsf ap aux da cache
  simp only [signingRep_same] at step
  exact step

end
end ShrincsGo
end Perennial
