import Shrincs.Hmac

/-!
  # The SHRINCS message randomizers

  Go's `prfMsgSL` and `prfMsgSF` (btcd `shrincs/hash.go`) against the spec's
  `prfMsgSl` and `prfMsgSf`. Both key Go's HMAC with `hmac.New(sha256.New,
  key)`, write the inputs, and copy the first 16 bytes of `Sum(nil)` into a
  node; `Shrincs/Hmac.lean` proves that HMAC computes `hmacSha256`. The
  triples rest on the SHA-256 hypotheses of the Script proofs, the code
  assumptions `ShrincsCode`, `HmacCode` and `PrfMsgCode`, and
  `GodebugFips140NotOnly`, under which `crypto/hmac.New` does not take its
  FIPS 140-only branch.

  Checked claims:
  - `fill_set`, `fill_getElem`: the list facts of `prfMsgSF`'s loop that
    fills the key's last 48 bytes with `0xff`.
  - `wpPrfMsgSL`: `prfMsgSL(skPRF, optRand, msgs)` returns
    `prfMsgSl sk optRand msgs.flatten`.
  - `wpPrfMsgSF`: `prfMsgSF(skPRF, pkSeed, h, i, msgs)` returns
    `prfMsgSf sk pkSeed h i msgs.flatten`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- **The code assumptions of the randomizer proofs**: `prfMsgSL` and `prfMsgSF` are Goose's
translations of their Go bodies. -/
structure PrfMsgCode [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] : Prop where
  /-- `prfMsgSL` unfolds to its body. -/
  prfMsgSL_unfold : FuncUnfold prfMsgSL [] prfMsgSL.impl
  /-- `prfMsgSF` unfolds to its body. -/
  prfMsgSF_unfold : FuncUnfold prfMsgSF [] prfMsgSF.impl

/-- Setting the first `y` after a run of `a` copies of `x` to `x` extends the run by one. -/
theorem fill_set {α : Type} (A : List α) (a b : Nat) (x y : α) :
    (A ++ List.replicate a x ++ List.replicate (b + 1) y).set (A.length + a) x =
      A ++ List.replicate (a + 1) x ++ List.replicate b y := by
  rw [List.append_assoc, List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
    List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
    List.replicate_succ, List.set_cons_zero, List.replicate_succ', List.append_assoc,
    List.append_assoc, List.singleton_append]

/-- The element after a run of `a` copies of `x` that follows `A` is the first `y`. -/
theorem fill_getElem {α : Type} (A : List α) (a b : Nat) (x y : α) :
    (A ++ List.replicate a x ++ List.replicate (b + 1) y)[A.length + a]? = some y := by
  rw [List.getElem?_append_right (by simp)]
  simp

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- With `_K` initialised, `crypto/fips140`'s package state and a `fips140` setting other than
`only`, `prfMsgSL(skPRF, optRand, msgs)` for 16-byte arrays holding `sk1` and `r1` returns
`prfMsgSl sk1 r1 msgs.flatten` and gives the arrays and the message slices back. -/
theorem wpPrfMsgSL (K : ShrincsCode) (P : PrfMsgCode) (H : HmacCode) (KS : Sha256Code)
    (E : GenericSha256Executed) (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (hoff : TxscriptHash.GodebugFips140NotOnly)
    (sk r : Loc) (sk1 r1 : List UInt8) (dsk dr : DFrac)
    (smsgs : GoSlice) (slices : List GoSlice) (msgs : List (List w8)) (dqMsgs dqMsg : DFrac)
    (hlen : slices.length = msgs.length) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ sk ↦{dsk} (array.mk 16 (ofU8 sk1) : GoArray w8 16) ∗
        r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) : IProp GF) }}
      (App (App (App (Val (@! prfMsgSL)) (Val #sk)) (Val #r)) (Val #smsgs))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.prfMsgSl sk1 r1 (toU8 msgs.flatten))) :
          GoArray w8 16);
        sk ↦{dsk} (array.mk 16 (ofU8 sk1) : GoArray w8 16) ∗
        r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) }} := by
  have := KS.hash_type; have := KS.digest_type; have := K.node_type; have := P.prfMsgSL_unfold
  wp_start as ⟨Hsk, Hr, Hsl, Hms⟩
  wp_auto
  ihave %Hskl := array_len _ _ _ _ $$ Hsk
  have hsk16 : (ofU8 sk1).length = 16 := by simp at Hskl ⊢; omega
  have wk := array_window (V := w8) (GF := GF) sk 16 0 16 (ofU8 sk1) dsk (by omega) (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero,
    List.take_of_length_le (le_of_eq hsk16)] at wk
  icases wk $$ Hsk with ⟨Hks, Hkw⟩
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  wp_apply (wpHmacNew H KS E hoff _ (ofU8 sk1) dsk ⟨by omega, by omega⟩) $$ [Hks]
    as %hp ⟨Hks, Hst⟩
  · iframe
  ihave Hsk := Hkw $$ %_ %hsk16 Hks
  ihave #Hw := hmacWriteSpec H KS E hp (ofU8 sk1) $$ Hpkg
  set ii := interface.mk (go.GoType.PointerType crypto.internal.fips140.hmac.HMAC.ty) #hp
    with hii
  wp_apply (wpWriteArray ii (hmacState hp (ofU8 sk1)) [] r 16 (ofU8 r1) dr (by norm_num))
    $$ [Hst Hr] as ⟨Hst, Hr⟩
  · iframe; iframe Hw
  wp_apply (wpWriteAll K KS ii (hmacState hp (ofU8 sk1)) _ smsgs slices msgs dqMsgs dqMsg hlen)
    $$ [Hst Hsl Hms] as ⟨Hst, Hsl, Hms⟩
  · iframe; iframe Hw
  (try wp_auto)
  wp_apply (wpHmacSum H KS E hR hp _ _) $$ [Hst] as %rs ⟨Hrs, Hst⟩
  · iframe
  ihave %Hrsl := ownSlice_len $$ Hrs
  rw [show (zero_val (GoArray w8 16) : GoArray w8 16) =
    (array.mk 16 (List.replicate 16 (W8 0)) : GoArray w8 16) from rfl]
  have wo := array_window (V := w8) (GF := GF) out_ptr 16 0 16 (List.replicate 16 (W8 0))
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wo
  icases wo $$ out with ⟨Hwin, Hww⟩
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  wp_apply wp_slice_copy (V := w8) _ _ rs _ _ $$ [Hwin Hrs] as %n ⟨%Hn, Hwin, Hrs⟩
  · iframe
  set hm := ofU8 (BtcLean.HmacSha256.hmacSha256 (toU8 (ofU8 sk1))
    (toU8 ([] ++ ofU8 r1 ++ msgs.flatten))) with hhm
  have hml : hm.length = 32 := by simp [hhm, BtcLean.HmacSha256.hmacSha256_length]
  have hd : List.take (List.take 16 (List.replicate 16 (W8 0))).length hm ++
      List.drop hm.length (List.take 16 (List.replicate 16 (W8 0))) = hm.take 16 := by
    simp [hml]
  rw [hd, show ((0 : Nat) : Int) = 0 from rfl]
  ihave Hout := Hww $$ %_ %(by simp [hml]) Hwin
  wp_auto
  have hsk : List.take 0 (ofU8 sk1) ++ ofU8 sk1 ++ List.drop 16 (ofU8 sk1) = ofU8 sk1 := by
    simp [List.drop_of_length_le (le_of_eq hsk16)]
  have hres : List.take 0 (List.replicate 16 (W8 0)) ++ hm.take 16 ++
      List.drop 16 (List.replicate 16 (W8 0)) =
      ofU8 (BtcLean.Shrincs.prfMsgSl sk1 r1 (toU8 msgs.flatten)) := by
    rw [hhm]
    simp only [List.nil_append, TxscriptCrypto.toU8_append, TxscriptCrypto.toU8_ofU8]
    simp [BtcLean.Shrincs.prfMsgSl, List.map_take]
  rw [hsk, hres]
  iapply HΦ
  iframe

/-- With `_K` initialised, `crypto/fips140`'s package state and a `fips140` setting other than
`only`, `prfMsgSF(skPRF, pkSeed, h, i, msgs)` for 16-byte arrays holding `sk1` and `pk1` returns
`prfMsgSf sk1 pk1 h i msgs.flatten` and gives the arrays and the message slices back. -/
theorem wpPrfMsgSF (K : ShrincsCode) (P : PrfMsgCode) (H : HmacCode) (KS : Sha256Code)
    (E : GenericSha256Executed) (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (hoff : TxscriptHash.GodebugFips140NotOnly)
    (sk pk : Loc) (sk1 pk1 : List UInt8) (dsk dpk : DFrac) (h : w8) (i : w64)
    (smsgs : GoSlice) (slices : List GoSlice) (msgs : List (List w8)) (dqMsgs dqMsg : DFrac)
    (hlen : slices.length = msgs.length) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ sk ↦{dsk} (array.mk 16 (ofU8 sk1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) : IProp GF) }}
      (App (App (App (App (App (Val (@! prfMsgSF)) (Val #sk)) (Val #pk)) (Val #h)) (Val #i))
        (Val #smsgs))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.prfMsgSf sk1 pk1 h.toNat i.toNat
          (toU8 msgs.flatten))) : GoArray w8 16);
        sk ↦{dsk} (array.mk 16 (ofU8 sk1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) }} := by
  have := KS.hash_type; have := KS.digest_type; have := K.node_type; have := P.prfMsgSF_unfold
  wp_start as ⟨Hsk, Hpk, Hsl, Hms⟩
  wp_auto
  ihave %Hskl := array_len _ _ _ _ $$ Hsk
  have hsk16 : (ofU8 sk1).length = 16 := by simp at Hskl ⊢; omega
  rw [show (zero_val (GoArray w8 64) : GoArray w8 64) =
    (array.mk 64 (List.replicate 64 (W8 0)) : GoArray w8 64) from rfl]
  have wk := array_window (V := w8) (GF := GF) key_ptr 64 0 64 (List.replicate 64 (W8 0))
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  have ws := array_window (V := w8) (GF := GF) sk 16 0 16 (ofU8 sk1) dsk (by omega) (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero,
    List.take_of_length_le (le_of_eq hsk16)] at wk ws
  icases wk $$ key with ⟨Hkw, Hkb⟩
  icases ws $$ Hsk with ⟨Hsw, Hsb⟩
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hkw Hsw] as %c ⟨%Hc, Hkw, Hsw⟩
  · iframe
  ihave Hsk := Hsb $$ %_ %hsk16 Hsw
  have hcp : List.take (List.take 64 (List.replicate 64 (W8 0))).length (ofU8 sk1) ++
      List.drop (ofU8 sk1).length (List.take 64 (List.replicate 64 (W8 0))) =
      ofU8 sk1 ++ List.replicate 48 (W8 0) := by
    simp [hsk16]
  rw [hcp]
  ihave key := Hkb $$ %_ %(by simp [hsk16]) Hkw
  simp only [List.take_zero, List.nil_append, List.drop_of_length_le (show
    (List.replicate 64 (W8 0)).length ≤ 64 by simp), List.append_nil,
    List.drop_of_length_le (le_of_eq hsk16)] at *
  ihave IH : iprop(∃ (k : w64),
      "i" ∷ i_ptr ↦ k ∗
      "key" ∷ key_ptr ↦ (array.mk 64 (ofU8 sk1 ++ List.replicate ((sint.Z k).toNat - 16) (W8 255) ++
        List.replicate (64 - (sint.Z k).toNat) (W8 0)) : GoArray w8 64) ∗
      "%Hk" ∷ ⌜16 ≤ sint.Z k ∧ sint.Z k ≤ 64⌝) $$ [i key]
  · iexists _
    iframe
    simp only [show sint.Z (W64 16) = 16 from rfl, show (16 : Int).toNat = 16 from rfl,
      Nat.sub_self, List.replicate_zero, List.append_nil]
    iframe
    ipureintro; decide
  wp_for IH
  wp_if_destruct
  · have hk64 : sint.Z k < 64 := lt_of_lt_of_eq Hif rfl
    set kn := (sint.Z k).toNat with hkn
    have hb : 0 ≤ sint.Z k ∧ sint.Z k < 64 := ⟨by omega, hk64⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    have hlist : ofU8 sk1 ++ List.replicate (kn - 16) (W8 255) ++ List.replicate (64 - kn) (W8 0) =
        ofU8 sk1 ++ List.replicate (kn - 16) (W8 255) ++ List.replicate ((63 - kn) + 1) (W8 0) := by
      rw [show 64 - kn = 63 - kn + 1 by omega]
    rw [hlist]
    have hidx : kn = (ofU8 sk1).length + (kn - 16) := by omega
    icases array_acc (V := w8) key_ptr (sint.Z k) _ _ _ (W8 0) hb.1
      (by
        have := fill_getElem (ofU8 sk1) (kn - 16) (63 - kn) (W8 255) (W8 0)
        rw [← hidx] at this
        exact this) $$ key with ⟨He, key⟩
    wp_auto
    ihave key := key $$ %_ He
    have hset := fill_set (ofU8 sk1) (kn - 16) (63 - kn) (W8 255) (W8 0)
    rw [← hidx, show kn - 16 + 1 = kn + 1 - 16 by omega] at hset
    rw [← hkn]
    dsimp only
    rw [hset]
    wp_for_post
    iframe
    iexists (k + W64 1)
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    rw [hk1, show (sint.Z k + 1).toNat = kn + 1 by omega,
      show 64 - (kn + 1) = 63 - kn by omega]
    iframe
    ipureintro; omega
  have hk64 : (sint.Z k).toNat = 64 := by
    have : ¬ sint.Z k < 64 := fun h' => Hif (lt_of_lt_of_eq h' rfl)
    omega
  rw [hk64, show 64 - 16 = 48 from rfl, Nat.sub_self, List.replicate_zero, List.append_nil]
  set key1 := ofU8 sk1 ++ List.replicate 48 (W8 255) with hkey1
  have hkl : key1.length = 64 := by simp [hkey1, hsk16]
  wp_apply (wpLeafPosition K h i)
  set lf := ofU8 (BtcLean.Shrincs.toBytesBE 1 h.toNat ++ BtcLean.Shrincs.toBytesBE 8 i.toNat)
    with hlf
  have wk := array_window (V := w8) (GF := GF) key_ptr 64 0 64 key1 (DFrac.own 1) (by omega)
    (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero,
    List.take_of_length_le (le_of_eq hkl)] at wk
  icases wk $$ key with ⟨Hks, Hkw⟩
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  wp_apply (wpHmacNew H KS E hoff _ key1 (DFrac.own 1) ⟨by omega, by omega⟩) $$ [Hks]
    as %hp ⟨Hks, Hst⟩
  · iframe
  ihave key := Hkw $$ %_ %hkl Hks
  ihave #Hw := hmacWriteSpec H KS E hp key1 $$ Hpkg
  set ii := interface.mk (go.GoType.PointerType crypto.internal.fips140.hmac.HMAC.ty) #hp
    with hii
  wp_apply (wpWriteArray ii (hmacState hp key1) [] pk 16 (ofU8 pk1) dpk (by norm_num))
    $$ [Hst Hpk] as ⟨Hst, Hpk⟩
  · iframe; iframe Hw
  wp_apply (wpWriteArray ii (hmacState hp key1) _ leaf_ptr 9 lf (DFrac.own 1) (by norm_num))
    $$ [Hst leaf] as ⟨Hst, leaf⟩
  · iframe; iframe Hw
  (try wp_auto)
  wp_apply (wpWriteAll K KS ii (hmacState hp key1) _ smsgs slices msgs dqMsgs dqMsg hlen)
    $$ [Hst Hsl Hms] as ⟨Hst, Hsl, Hms⟩
  · iframe; iframe Hw
  (try wp_auto)
  wp_apply (wpHmacSum H KS E hR hp _ _) $$ [Hst] as %rs ⟨Hrs, Hst⟩
  · iframe
  rw [show (zero_val (GoArray w8 16) : GoArray w8 16) =
    (array.mk 16 (List.replicate 16 (W8 0)) : GoArray w8 16) from rfl]
  have wo := array_window (V := w8) (GF := GF) out_ptr 16 0 16 (List.replicate 16 (W8 0))
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wo
  icases wo $$ out with ⟨Hwin, Hww⟩
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  wp_apply wp_slice_copy (V := w8) _ _ rs _ _ $$ [Hwin Hrs] as %n ⟨%Hn, Hwin, Hrs⟩
  · iframe
  set hm := ofU8 (BtcLean.HmacSha256.hmacSha256 (toU8 key1)
    (toU8 ([] ++ ofU8 pk1 ++ lf ++ msgs.flatten))) with hhm
  have hml : hm.length = 32 := by simp [hhm, BtcLean.HmacSha256.hmacSha256_length]
  have hd : List.take (List.take 16 (List.replicate 16 (W8 0))).length hm ++
      List.drop hm.length (List.take 16 (List.replicate 16 (W8 0))) = hm.take 16 := by
    simp [hml]
  rw [hd, show ((0 : Nat) : Int) = 0 from rfl]
  ihave Hout := Hww $$ %_ %(by simp [hml]) Hwin
  wp_auto
  have hres : List.take 0 (List.replicate 16 (W8 0)) ++ hm.take 16 ++
      List.drop 16 (List.replicate 16 (W8 0)) =
      ofU8 (BtcLean.Shrincs.prfMsgSf sk1 pk1 h.toNat i.toNat (toU8 msgs.flatten)) := by
    rw [hhm, hkey1, hlf]
    simp only [List.nil_append, TxscriptCrypto.toU8_append, TxscriptCrypto.toU8_ofU8]
    simp [BtcLean.Shrincs.prfMsgSf, BtcLean.Shrincs.replicate, List.map_take]
  rw [hres]
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
