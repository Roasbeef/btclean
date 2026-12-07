import Shrincs.Hasher
import Shrincs.Address

/-!
  # The SHRINCS message hashes and message digest

  Go's `hMsgSL`, `hMsgSF` and `digestMessage` (btcd `shrincs/hash.go` and
  `shrincs/shrincs.go`) against the spec's `hMsgSl`, `hMsgSf` and
  `slhDsaDigestMessage`. The message arrives as a slice of byte slices
  `msgs`, which `writeAll` writes in order, so the spec's message is their
  concatenation `msgs.flatten`. Each hash call builds two fresh SHA-256
  digests with `sha256.New`, so these triples rest on the Script proofs'
  SHA-256 hypotheses (`Sha256Code`, `GenericSha256Executed`,
  `RecordApprovedSpec`) and the SHRINCS code assumptions (`ShrincsCode`),
  and on nothing about the saved hasher state: `UnmarshalContract` is not
  used here.

  `HMsgSLContract`, `HMsgSFContract` and `DigestMessageContract` state the
  three triples as propositions, quantified over every input, for callers
  that take them as hypotheses; the `_of` theorems discharge them.

  Checked claims:
  - `wpWriteAll`: `writeAll(w, msgs)` appends the bytes of every slice, in
    order, to the writer's state.
  - `wpHMsgSL`: `hMsgSL(r, pk, root, msgs)` returns
    `hMsgSl r pk root msgs.flatten`.
  - `wpLeafPosition`: `leafPosition(h, i)` returns `h ‖ i` in one and eight
    big-endian bytes.
  - `wpHMsgSF`: `hMsgSF(r, pk, root, h, i, msgs)` returns
    `hMsgSf r pk root h i msgs.flatten`.
  - `wpDigestMessage`: `digestMessage(r, pk, root, msgs)` returns the FORS
    digest, tree index and leaf index of `slhDsaDigestMessage`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs
open BtcLean.Shrincs (toBytesBE fromBytesBE)

namespace ShrincsGo

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Writing the whole of an `n`-byte array `m[:]` to a writer whose state is
`S bs` leaves the state `S (bs ++ l)`, for the array's bytes `l`, and gives
the array back. -/
theorem wpWriteArray (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (m : Loc) (n : Nat) (l : List w8) (dm : DFrac) (hn : n < 2 ^ 63) :
    {{ (TxscriptSighash.writeSpec GF ii S ∗ S bs ∗
        m ↦{dm} (array.mk (n : Int) l : GoArray w8 n) : IProp GF) }}
      (App (Val #(methods ii.ty go!"Write" ii.v))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) m) (W64 (n : Int) - W64 0)
          (W64 (n : Int) - W64 0))))
    {{ RET (PairV #(W64 (l.length : Int)) #interface.nil); S (bs ++ l) ∗
        m ↦{dm} (array.mk (n : Int) l : GoArray w8 n) }} := by
  iintro %Φ ⟨#Hw, HS, Hm⟩ HΦ
  ihave %Hl := array_len _ _ _ _ $$ Hm
  have wm := array_window (V := w8) (GF := GF) m n 0 n l dm (by omega) le_rfl hn
  simp only [Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wm
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl,
    show (W64 0 : w64) = W64 ((0 : Nat) : Int) from rfl]
  icases wm $$ Hm with ⟨Hs, Hback⟩
  have hl : l.take n = l := List.take_of_length_le (by omega)
  rw [hl]
  wp_apply (TxscriptSighash.writeSpec_write (GF := GF) ii S bs _ dm l) $$ [HS Hs] as ⟨HS, Hs⟩
  · iframe; iframe Hw
  ihave Hm := Hback $$ %l %(by omega) Hs
  rw [List.take_zero, List.nil_append, List.drop_of_length_le (by omega), List.append_nil]
  iapply HΦ
  iframe
/-- `writeAll(w, msgs)` for a SHA-256 writer whose state is `S bs` and a slice
of byte slices holding `msgs` leaves the state `S (bs ++ msgs.flatten)` and
gives the slices back. -/
theorem wpWriteAll (K : ShrincsCode) (KS : Sha256Code)
    (ii : GoInterfaceOk) (S : List w8 → IProp GF) (bs : List w8)
    (smsgs : GoSlice) (slices : List GoSlice) (msgs : List (List w8)) (dqMsgs dqMsg : DFrac)
    (hlen : slices.length = msgs.length) :
    {{ (TxscriptSighash.writeSpec GF ii S ∗ S bs ∗ smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) : IProp GF) }}
      (App (App (Val (@! writeAll)) (Val #(interface.ok ii))) (Val #smsgs))
    {{ RET #(); S (bs ++ msgs.flatten) ∗ smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) }} := by
  have := KS.hash_type; have := K.writeAll_unfold
  wp_start as ⟨#Hw, HS, Hsl, Hms⟩
  wp_auto
  ihave %Hslen := ownSlice_len $$ Hsl
  ihave IH : iprop(∃ (n : w64) (vm : GoSlice),
      "i" ∷ i_ptr ↦ n ∗ "p" ∷ p_ptr ↦ vm ∗
      "HS" ∷ S (bs ++ (msgs.take (sint.Z n).toNat).flatten) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z smsgs.len⌝) $$ [i p HS]
  · iexists _, _
    iframe
    simp only [show sint.Z (W64 0) = 0 from rfl, Int.toNat_zero, List.take_zero,
      List.flatten_nil, List.append_nil]
    iframe
    ipureintro
    exact ⟨le_refl _, Hslen.2⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : (sint.Z n).toNat < slices.length := by word
    obtain ⟨sn, Hsn⟩ : ∃ sn, slices[(sint.Z n).toNat]? = some sn :=
      ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨dn, Hdn⟩ : ∃ dn, msgs[(sint.Z n).toNat]? = some dn :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hbound : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z smsgs.len := ⟨Hn.1, Hif⟩
    simp only [Hbound, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index smsgs (sint.Z n) slices dqMsgs sn Hn.1 $$ [Hsl] with Hsl
    · iframe; ipureintro; exact Hsn
    have Hz : (slices.zip msgs)[(sint.Z n).toNat]? = some (sn, dn) := by
      simp [List.getElem?_zip_eq_some, Hsn, Hdn]
    icases (BigSepL.bigSepL_lookup_acc (Φ := fun _ q => (q.1 ↦*{dqMsg} q.2 : IProp GF)) Hz).1
      $$ Hms with ⟨Hel, Hback⟩
    wp_apply (TxscriptSighash.writeSpec_write (GF := GF) ii S _ sn dqMsg dn)
      $$ [HS Hel] as ⟨HS, Hel⟩
    · iframe; iframe Hw
    wp_for_post
    have hset : (slices.zip msgs).set (sint.Z n).toNat (sn, dn) = slices.zip msgs := by
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp Hz
      rw [← heq]; exact List.set_getElem_self hlt
    ihave Hms := Hback $$ %((sn, dn)) Hel
    rw [hset]
    have hn1 : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by word
    have htake : (msgs.take ((sint.Z n).toNat + 1)).flatten =
        (msgs.take (sint.Z n).toNat).flatten ++ dn := by
      rw [List.take_add_one, Hdn]; simp
    iframe
    iexists (n + W64 1), sn
    iframe
    rw [hn1, htake]
    simp only [List.append_assoc]
    iframe
    ipureintro
    word
  · have hend : (sint.Z n).toNat = msgs.length := by word
    rw [hend, List.take_of_length_le (le_refl _)]
    iapply HΦ
    iframe

/-- `hMsgSL(r, pk, root, msgs)` for 16-byte arrays holding `r1`, `pk1` and
`root1` returns `hMsgSl r1 pk1 root1 msgs.flatten` and gives the arrays and
the message slices back. -/
theorem wpHMsgSL (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (r pk root : Loc) (r1 pk1 root1 : List UInt8) (dr dpk drt : DFrac)
    (smsgs : GoSlice) (slices : List GoSlice) (msgs : List (List w8)) (dqMsgs dqMsg : DFrac)
    (hlen : slices.length = msgs.length) :
    {{ (sha256Pkg ∗ r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) : IProp GF) }}
      (App (App (App (App (Val (@! hMsgSL)) (Val #r)) (Val #pk)) (Val #root)) (Val #smsgs))
    {{ RET #(array.mk 32 (ofU8 (BtcLean.Shrincs.hMsgSl r1 pk1 root1 (toU8 msgs.flatten))) :
          GoArray w8 32);
        r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) }} := by
  have := KS.hash_type; have := KS.digest_type; have := K.node_type; have := K.hMsgSL_unfold
  wp_start as ⟨Hr, Hpk, Hroot, Hsl, Hms⟩
  wp_auto
  wp_apply (wpHashNew KS E) as %p ⟨%v, Hp, %Hv⟩
  ihave #Hw := digestWriteSpec KS E (interface.mk (go.GoType.PointerType Digest.ty) #p) $$ Hpkg
  set ii := interface.mk (go.GoType.PointerType Digest.ty) #p with hii
  ihave Hd : iprop(sha256Digest (GF := GF) ii []) $$ [Hp]
  · iexists p, v; iframe; ipureintro; exact ⟨rfl, Hv⟩
  wp_apply (wpWriteArray ii (sha256Digest ii) [] r 16 (ofU8 r1) dr (by norm_num))
    $$ [Hd Hr] as ⟨Hd, Hr⟩
  · iframe; iframe Hw
  wp_apply (wpWriteArray ii (sha256Digest ii) _ pk 16 (ofU8 pk1) dpk (by norm_num))
    $$ [Hd Hpk] as ⟨Hd, Hpk⟩
  · iframe; iframe Hw
  (try wp_auto)
  wp_apply (wpWriteArray ii (sha256Digest ii) _ root 16 (ofU8 root1) drt (by norm_num))
    $$ [Hd Hroot] as ⟨Hd, Hroot⟩
  · iframe; iframe Hw
  (try wp_auto)
  wp_apply (wpWriteAll K KS ii (sha256Digest ii) _ smsgs slices msgs dqMsgs dqMsg hlen)
    $$ [Hd Hsl Hms] as ⟨Hd, Hsl, Hms⟩
  · iframe; iframe Hw
  wp_apply (wpHashNew KS E) as %q ⟨%w, Hq, %Hw0⟩
  ihave #Hwo := digestWriteSpec KS E (interface.mk (go.GoType.PointerType Digest.ty) #q) $$ Hpkg
  set io := interface.mk (go.GoType.PointerType Digest.ty) #q with hio
  ihave Ho : iprop(sha256Digest (GF := GF) io []) $$ [Hq]
  · iexists q, w; iframe; ipureintro; exact ⟨rfl, Hw0⟩
  wp_apply (wpWriteArray io (sha256Digest io) [] r 16 (ofU8 r1) dr (by norm_num))
    $$ [Ho Hr] as ⟨Ho, Hr⟩
  · iframe; iframe Hwo
  wp_apply (wpWriteArray io (sha256Digest io) _ pk 16 (ofU8 pk1) dpk (by norm_num))
    $$ [Ho Hpk] as ⟨Ho, Hpk⟩
  · iframe; iframe Hwo
  (try wp_auto)
  wp_apply (digestSumNilContract_of KS E hR ii _) $$ [Hd] as %rs ⟨Hrs, Hd⟩
  · iframe
  wp_apply (TxscriptSighash.writeSpec_write (GF := GF) io (sha256Digest io) _ rs _ _)
    $$ [Ho Hrs] as ⟨Ho, Hrs⟩
  · iframe; iframe Hwo
  wp_apply (wp_slice_make2 (V := w8) (st := go.byte.SliceType) (t := go.byte) (W64 4))
    as %zs ⟨Hzs, Hzc⟩
  · ipureintro; decide
  wp_apply (TxscriptSighash.writeSpec_write (GF := GF) io (sha256Digest io) _ zs _ _)
    $$ [Ho Hzs] as ⟨Ho, Hzs⟩
  · iframe; iframe Hwo
  (try wp_auto)
  wp_apply (wpSumIntoArray KS E hR io _ out_ptr _) $$ [Ho out] as %s ⟨Ho, out⟩
  · iframe
  have hval : toU8 ([] ++ ofU8 r1 ++ ofU8 pk1 ++ ofU8 (BtcLean.Sha256.sha256 (toU8
      ([] ++ ofU8 r1 ++ ofU8 pk1 ++ ofU8 root1 ++ msgs.flatten))) ++
      List.replicate 4 (zero_val w8)) =
      r1 ++ pk1 ++ BtcLean.Sha256.sha256 (r1 ++ pk1 ++ root1 ++ toU8 msgs.flatten) ++
        BtcLean.Shrincs.zeros 4 := by
    simp only [List.nil_append, TxscriptCrypto.toU8_append, TxscriptCrypto.toU8_ofU8]
    rfl
  rw [hval, show BtcLean.Sha256.sha256 (r1 ++ pk1 ++
      BtcLean.Sha256.sha256 (r1 ++ pk1 ++ root1 ++ toU8 msgs.flatten) ++
      BtcLean.Shrincs.zeros 4) = BtcLean.Shrincs.hMsgSl r1 pk1 root1 (toU8 msgs.flatten) from rfl]
  iapply HΦ
  iframe


/-- `leafPosition(height, index)` returns the nine bytes of the height and the
big-endian index, `toBytesBE 1 height ++ toBytesBE 8 index`. -/
theorem wpLeafPosition (K : ShrincsCode) (h : w8) (i : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! leafPosition)) (Val #h)) (Val #i))
    {{ RET #(array.mk 9 (ofU8 (toBytesBE 1 h.toNat ++ toBytesBE 8 i.toNat)) : GoArray w8 9);
        True }} := by
  have := K.bigEndian_type; have := K.leafPosition_unfold
  wp_start
  ihave #Hle := bigEndian_global (zero_val _) K.bigEndian_nonnull
  wp_auto
  icases array_acc (V := w8) _ (sint.Z (W64 0)) _ _ _ (W8 0) (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; rfl) $$ leaf with ⟨He, leaf⟩
  wp_auto
  ihave leaf := leaf $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat]
  have hz : (zero_val (GoArray w8 9)).arr.set 0 h =
      [h, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0] := by
    rfl
  rw [hz]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hi⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7,
      ofU8 (toBytesBE 8 i.toNat) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    have := ofU8_toBytesBE_length 8 i.toNat
    match ofU8 (toBytesBE 8 i.toNat), this with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  have hp := wpPutUint64At (GF := GF) (zero_val _) leaf_ptr 9 1
    [h, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0] i (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd, hi, List.take, List.drop,
    List.cons_append, List.nil_append] at hp
  wp_method_call
  wp_auto
  wp_apply hp $$ [leaf] with leaf
  · iexact leaf
  have hpk : ofU8 (toBytesBE 1 h.toNat ++ toBytesBE 8 i.toNat) =
      [h, b0, b1, b2, b3, b4, b5, b6, b7] := by
    have hm : ∀ x y : List UInt8, ofU8 (x ++ y) = ofU8 x ++ ofU8 y :=
      fun _ _ => List.map_append ..
    simp only [hm, be8, hi, List.cons_append, List.nil_append]
  rw [hpk]
  iapply HΦ $$ %trivial

/-- `hMsgSF(r, pk, root, h, i, msgs)` for 16-byte arrays holding `r1`, `pk1`
and `root1` returns `hMsgSf r1 pk1 root1 h i msgs.flatten` and gives the
arrays and the message slices back. -/
theorem wpHMsgSF (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (r pk root : Loc) (r1 pk1 root1 : List UInt8) (dr dpk drt : DFrac) (h : w8) (i : w64)
    (smsgs : GoSlice) (slices : List GoSlice) (msgs : List (List w8)) (dqMsgs dqMsg : DFrac)
    (hlen : slices.length = msgs.length) :
    {{ (sha256Pkg ∗ r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) : IProp GF) }}
      (App (App (App (App (App (App (Val (@! hMsgSF)) (Val #r)) (Val #pk)) (Val #root))
        (Val #h)) (Val #i)) (Val #smsgs))
    {{ RET #(array.mk 32 (ofU8 (BtcLean.Shrincs.hMsgSf r1 pk1 root1 h.toNat i.toNat
          (toU8 msgs.flatten))) : GoArray w8 32);
        r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) }} := by
  have := KS.hash_type; have := KS.digest_type; have := K.node_type; have := K.hMsgSF_unfold
  wp_start as ⟨Hr, Hpk, Hroot, Hsl, Hms⟩
  wp_auto
  wp_apply (wpLeafPosition K h i)
  set lf := ofU8 (toBytesBE 1 h.toNat ++ toBytesBE 8 i.toNat) with hlf
  wp_apply (wpHashNew KS E) as %p ⟨%v, Hp, %Hv⟩
  ihave #Hw := digestWriteSpec KS E (interface.mk (go.GoType.PointerType Digest.ty) #p) $$ Hpkg
  set ii := interface.mk (go.GoType.PointerType Digest.ty) #p with hii
  ihave Hd : iprop(sha256Digest (GF := GF) ii []) $$ [Hp]
  · iexists p, v; iframe; ipureintro; exact ⟨rfl, Hv⟩
  wp_apply (wpWriteArray ii (sha256Digest ii) [] r 16 (ofU8 r1) dr (by norm_num))
    $$ [Hd Hr] as ⟨Hd, Hr⟩
  · iframe; iframe Hw
  wp_apply (wpWriteArray ii (sha256Digest ii) _ pk 16 (ofU8 pk1) dpk (by norm_num))
    $$ [Hd Hpk] as ⟨Hd, Hpk⟩
  · iframe; iframe Hw
  (try wp_auto)
  wp_apply (wpWriteArray ii (sha256Digest ii) _ root 16 (ofU8 root1) drt (by norm_num))
    $$ [Hd Hroot] as ⟨Hd, Hroot⟩
  · iframe; iframe Hw
  wp_apply (wpWriteArray ii (sha256Digest ii) _ leaf_ptr 9 lf (DFrac.own 1) (by norm_num))
    $$ [Hd leaf] as ⟨Hd, leaf⟩
  · iframe; iframe Hw
  (try wp_auto)
  wp_apply (wpWriteAll K KS ii (sha256Digest ii) _ smsgs slices msgs dqMsgs dqMsg hlen)
    $$ [Hd Hsl Hms] as ⟨Hd, Hsl, Hms⟩
  · iframe; iframe Hw
  wp_apply (wpHashNew KS E) as %q ⟨%w, Hq, %Hw0⟩
  ihave #Hwo := digestWriteSpec KS E (interface.mk (go.GoType.PointerType Digest.ty) #q) $$ Hpkg
  set io := interface.mk (go.GoType.PointerType Digest.ty) #q with hio
  ihave Ho : iprop(sha256Digest (GF := GF) io []) $$ [Hq]
  · iexists q, w; iframe; ipureintro; exact ⟨rfl, Hw0⟩
  wp_apply (wpWriteArray io (sha256Digest io) [] r 16 (ofU8 r1) dr (by norm_num))
    $$ [Ho Hr] as ⟨Ho, Hr⟩
  · iframe; iframe Hwo
  wp_apply (wpWriteArray io (sha256Digest io) _ pk 16 (ofU8 pk1) dpk (by norm_num))
    $$ [Ho Hpk] as ⟨Ho, Hpk⟩
  · iframe; iframe Hwo
  (try wp_auto)
  wp_apply (digestSumNilContract_of KS E hR ii _) $$ [Hd] as %rs ⟨Hrs, Hd⟩
  · iframe
  wp_apply (TxscriptSighash.writeSpec_write (GF := GF) io (sha256Digest io) _ rs _ _)
    $$ [Ho Hrs] as ⟨Ho, Hrs⟩
  · iframe; iframe Hwo
  wp_apply (wpWriteArray io (sha256Digest io) _ leaf_ptr 9 lf (DFrac.own 1) (by norm_num))
    $$ [Ho leaf] as ⟨Ho, leaf⟩
  · iframe; iframe Hwo
  (try wp_auto)
  wp_apply (wpSumIntoArray KS E hR io _ out_ptr _) $$ [Ho out] as %s ⟨Ho, out⟩
  · iframe
  have hval : toU8 ([] ++ ofU8 r1 ++ ofU8 pk1 ++ ofU8 (BtcLean.Sha256.sha256 (toU8
      ([] ++ ofU8 r1 ++ ofU8 pk1 ++ ofU8 root1 ++ lf ++ msgs.flatten))) ++ lf) =
      r1 ++ pk1 ++ BtcLean.Sha256.sha256 (r1 ++ pk1 ++ root1 ++
        (toBytesBE 1 h.toNat ++ toBytesBE 8 i.toNat) ++ toU8 msgs.flatten) ++
        (toBytesBE 1 h.toNat ++ toBytesBE 8 i.toNat) := by
    simp only [hlf, List.nil_append, TxscriptCrypto.toU8_append, TxscriptCrypto.toU8_ofU8]
  rw [hval, show BtcLean.Sha256.sha256 (r1 ++ pk1 ++ BtcLean.Sha256.sha256 (r1 ++ pk1 ++ root1 ++
        (toBytesBE 1 h.toNat ++ toBytesBE 8 i.toNat) ++ toU8 msgs.flatten) ++
        (toBytesBE 1 h.toNat ++ toBytesBE 8 i.toNat)) =
      BtcLean.Shrincs.hMsgSf r1 pk1 root1 h.toNat i.toNat (toU8 msgs.flatten) from rfl]
  iapply HΦ
  iframe


/-- `copy(l[lo:hi], s[slo:shi])` between two byte arrays, with windows of equal
length `hi - lo = shi - slo`, overwrites bytes `lo` to `hi` of `l` with bytes
`slo` to `shi` of `s` and gives `s` back. -/
theorem wpCopyWindow (l : Loc) (n lo hi : Nat) (B : List w8) (s : Loc) (m slo shi : Nat)
    (S : List w8) (ds : DFrac) (hB : B.length = n) (hS : S.length = m) (h1 : lo ≤ hi)
    (h2 : hi ≤ n) (h3 : slo ≤ shi) (h4 : shi ≤ m) (hk : hi - lo = shi - slo) (hn : n < 2 ^ 63)
    (hm : m < 2 ^ 63) :
    {{ (l ↦ (array.mk (n : Int) B : GoArray w8 n) ∗
        s ↦{ds} (array.mk (m : Int) S : GoArray w8 m) : IProp GF) }}
      (App (App (Val #(functions go.copy [go.byte.SliceType]))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 (lo : Int))) l)
          (W64 (hi : Int) - W64 (lo : Int)) (W64 (n : Int) - W64 (lo : Int)))))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 (slo : Int))) s)
          (W64 (shi : Int) - W64 (slo : Int)) (W64 (m : Int) - W64 (slo : Int)))))
    {{ (r : w64), RET #r; l ↦ (array.mk (n : Int)
          (B.take lo ++ (S.drop slo).take (shi - slo) ++ B.drop hi) : GoArray w8 n) ∗
        s ↦{ds} (array.mk (m : Int) S : GoArray w8 m) }} := by
  iintro %Φ ⟨Hl, Hs⟩ HΦ
  have wl := array_window (V := w8) (GF := GF) l n lo hi B (DFrac.own 1) h1 h2 hn
  have ws := array_window (V := w8) (GF := GF) s m slo shi S ds h3 h4 hm
  have hlo : sint.Z (W64 (lo : Int)) = (lo : Int) := by
    have : (lo : Int) < 2 ^ 63 := by omega
    word
  have hslo : sint.Z (W64 (slo : Int)) = (slo : Int) := by
    have : (slo : Int) < 2 ^ 63 := by omega
    word
  rw [hlo, hslo]
  icases wl $$ Hl with ⟨Hls, Hlw⟩
  icases ws $$ Hs with ⟨Hss, Hsw⟩
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hls Hss] as %r ⟨%Hr, Hls, Hss⟩
  · iframe
  have e1 : ((B.drop lo).take (hi - lo)).length = hi - lo := by simp; omega
  have e2 : ((S.drop slo).take (shi - slo)).length = shi - slo := by simp; omega
  have hc : List.take (hi - lo) ((S.drop slo).take (shi - slo)) ++
      List.drop (shi - slo) ((B.drop lo).take (hi - lo)) = (S.drop slo).take (shi - slo) := by
    rw [List.take_of_length_le (l := (S.drop slo).take (shi - slo)) (by omega),
      List.drop_of_length_le (l := (B.drop lo).take (hi - lo)) (by omega), List.append_nil]
  rw [e1, e2, hc]
  have e3 : ((S.drop slo).take (shi - slo)).length = hi - lo := by omega
  ihave Hl := Hlw $$ %_ %e3 Hls
  ihave Hs := Hsw $$ %_ %e2 Hss
  have hs : S.take slo ++ (S.drop slo).take (shi - slo) ++ S.drop shi = S := by
    rw [List.append_assoc, show S.drop shi = (S.drop slo).drop (shi - slo) by
      rw [List.drop_drop]; congr 1; omega, List.take_append_drop, List.take_append_drop]
  rw [hs]
  iapply HΦ
  iframe

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- Leading zero bytes do not change a big-endian number. -/
private theorem fromBytesBE_replicate_zero (k : Nat) (x : List UInt8) :
    fromBytesBE (List.replicate k 0 ++ x) = fromBytesBE x := by
  unfold fromBytesBE
  rw [List.foldl_append]
  have hz : ∀ k, List.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0
      (List.replicate k 0) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ] using ih
  rw [hz]

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- Masking a 64-bit word with `2^36 - 1` keeps its value modulo `2^36`. -/
private theorem ofNat_and_mask36 (n : Nat) :
    (BitVec.ofNat 64 n &&& W64 68719476735) = BitVec.ofNat 64 (n % 2 ^ 36) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (W64 68719476735).toNat = 2 ^ 36 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- Widening a 16-bit word to 32 bits and masking it with `2^9 - 1` keeps its value
modulo `2^9`. -/
private theorem widen_and_mask9 (n : Nat) :
    (W32 (uint.Z (BitVec.ofNat 16 n)) &&& W32 511) = BitVec.ofNat 32 (n % 2 ^ 9) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (W32 511).toNat = 2 ^ 9 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [uint.Z, BitVec.toNat_ofNat, W32, BitVec.toNat_ofInt]
  omega

/-- `digestMessage(r, pk, root, msgs)` for 16-byte arrays holding `r1`, `pk1`
and `root1` returns the 17-byte FORS digest, the tree index and the leaf
index of `slhDsaDigestMessage r1 pk1 root1 msgs.flatten`, and gives the
arrays and the message slices back. -/
theorem wpDigestMessage (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (r pk root : Loc) (r1 pk1 root1 : List UInt8) (dr dpk drt : DFrac)
    (smsgs : GoSlice) (slices : List GoSlice) (msgs : List (List w8)) (dqMsgs dqMsg : DFrac)
    (hlen : slices.length = msgs.length) :
    {{ (sha256Pkg ∗ r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) : IProp GF) }}
      (App (App (App (App (Val (@! digestMessage)) (Val #r)) (Val #pk)) (Val #root)) (Val #smsgs))
    {{ RET (PairV (PairV
          #(array.mk 17 (ofU8 (BtcLean.Shrincs.slhDsaDigestMessage r1 pk1 root1
            (toU8 msgs.flatten)).1) : GoArray w8 17)
          #(BitVec.ofNat 64 (BtcLean.Shrincs.slhDsaDigestMessage r1 pk1 root1
            (toU8 msgs.flatten)).2.1))
          #(BitVec.ofNat 32 (BtcLean.Shrincs.slhDsaDigestMessage r1 pk1 root1
            (toU8 msgs.flatten)).2.2));
        r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) }} := by
  have := K.node_type; have := K.digestMessage_unfold; have := K.bigEndian_type
  wp_start as ⟨Hr, Hpk, Hroot, Hsl, Hms⟩
  ihave #Hle := bigEndian_global (zero_val _) K.bigEndian_nonnull
  wp_auto
  wp_apply (wpHMsgSL K KS E hR r pk root r1 pk1 root1 dr dpk drt smsgs slices msgs dqMsgs dqMsg
    hlen) $$ [Hr Hpk Hroot Hsl Hms] as ⟨Hr, Hpk, Hroot, Hsl, Hms⟩
  · iframe
  set D := ofU8 (BtcLean.Shrincs.hMsgSl r1 pk1 root1 (toU8 msgs.flatten)) with hD
  have hD32 : D.length = 32 := by simp [hD, ofU8]
  have c1 := wpCopyWindow (GF := GF) forsDigest_ptr 17 0 17 (List.replicate 17 (W8 0))
    digest_ptr 32 0 17 D (DFrac.own 1) (by simp) hD32 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at c1
  wp_apply c1 $$ [forsDigest digest] as %n1 ⟨forsDigest, digest⟩
  · iframe
  have c2 := wpCopyWindow (GF := GF) treeBytes_ptr 8 3 8 (List.replicate 8 (W8 0))
    digest_ptr 32 17 22 D (DFrac.own 1) (by simp) hD32 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at c2
  wp_apply c2 $$ [treeBytes digest] as %n2 ⟨treeBytes, digest⟩
  · iframe
  wp_method_call
  wp_auto
  set TB := List.take 3 (List.replicate 8 (W8 0)) ++ List.take (22 - 17) (List.drop 17 D) ++
    List.drop 8 (List.replicate 8 (W8 0)) with hTB
  have hTB8 : TB.length = 8 := by simp [hTB, hD32]
  have wt := array_window (V := w8) (GF := GF) treeBytes_ptr 8 0 8 TB (DFrac.own 1) (by omega)
    (by omega) (by norm_num)
  rw [show (TB.drop 0).take (8 - 0) = TB ++ [] by simp [hTB8]] at wt
  simp only [Nat.cast_ofNat, Nat.cast_zero] at wt
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wt $$ treeBytes with ⟨Hts, Htw⟩
  wp_apply wpUint64 (GF := GF) (zero_val _) _ TB [] (DFrac.own 1) hTB8 $$ [Hts] as Hts
  · iframe
  wp_method_call
  have wd := array_window (V := w8) (GF := GF) digest_ptr 32 22 32 D (DFrac.own 1) (by omega)
    (by omega) (by norm_num)
  set LB := (D.drop 22).take (32 - 22) with hLB
  rw [← List.take_append_drop 2 LB] at wd
  simp only [Nat.cast_ofNat] at wd
  rw [show sint.Z (W64 22) = ((22 : Nat) : Int) from rfl]
  icases wd $$ digest with ⟨Hds, Hdw⟩
  wp_auto
  wp_apply wpUint16 (GF := GF) (zero_val _) _ (LB.take 2) (LB.drop 2) (DFrac.own 1)
    (by simp [hLB, hD32]) $$ [Hds] as Hds
  · iframe
  set H := BtcLean.Shrincs.hMsgSl r1 pk1 root1 (toU8 msgs.flatten) with hH
  have hfd : List.take 0 (List.replicate 17 (W8 0)) ++ List.take (17 - 0) (List.drop 0 D) ++
      List.drop 17 (List.replicate 17 (W8 0)) =
      ofU8 (BtcLean.Shrincs.slhDsaDigestMessage r1 pk1 root1 (toU8 msgs.flatten)).1 := by
    simp [hD, hH, BtcLean.Shrincs.slhDsaDigestMessage, BtcLean.Shrincs.forsSize_eq.1, ofU8,
      List.map_take]
  have htb : fromBytesBE (toU8 TB) = fromBytesBE (BtcLean.Shrincs.slice H 17 22) := by
    simp only [hTB, hD, TxscriptCrypto.toU8_append]
    simp only [toU8, ofU8, BitVec.ofInt_ofNat, List.reduceReplicate, List.take_succ_cons,
      List.take_zero, List.map_cons, UInt8.ofBitVec_ofNat, List.map_nil, Nat.reduceSub,
      List.map_take, List.map_drop, List.map_map, List.cons_append, List.nil_append,
      List.drop_succ_cons, List.drop_nil, List.append_nil, Function.comp_def]
    exact fromBytesBE_replicate_zero 3 _
  have hlb : toU8 (LB.take 2) = BtcLean.Shrincs.slice H 22 24 := by
    rw [show LB.take 2 = ofU8 ((H.drop 22).take 2) by
      simp [hLB, hD, ofU8, List.map_take, List.map_drop, List.take_take],
      TxscriptCrypto.toU8_ofU8]
    rfl
  have hspec : BtcLean.Shrincs.slhDsaDigestMessage r1 pk1 root1 (toU8 msgs.flatten) =
      (H.take 17, fromBytesBE (BtcLean.Shrincs.slice H 17 22) % 2 ^ 36,
        fromBytesBE (BtcLean.Shrincs.slice H 22 24) % 2 ^ 9) := rfl
  rw [hfd, htb, hlb, ofNat_and_mask36, widen_and_mask9, hspec]
  iapply HΦ
  iframe


/-- **`hMsgSL` is `H_msg_sl`.** For 16-byte arrays holding `r1`, `pk1` and
`root1` and a slice of byte slices holding `msgs`, `hMsgSL(r, pk, root, msgs)`
returns `hMsgSl r1 pk1 root1 msgs.flatten` and gives everything back. -/
def HMsgSLContract : Prop :=
  ∀ (r pk root : Loc) (r1 pk1 root1 : List UInt8) (dr dpk drt : DFrac)
    (smsgs : GoSlice) (slices : List GoSlice) (msgs : List (List w8)) (dqMsgs dqMsg : DFrac),
    slices.length = msgs.length →
    {{ (sha256Pkg ∗ r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) : IProp GF) }}
      (App (App (App (App (Val (@! hMsgSL)) (Val #r)) (Val #pk)) (Val #root)) (Val #smsgs))
    {{ RET #(array.mk 32 (ofU8 (BtcLean.Shrincs.hMsgSl r1 pk1 root1 (toU8 msgs.flatten))) :
          GoArray w8 32);
        r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) }}

/-- `HMsgSLContract` holds under the SHRINCS code assumptions and the SHA-256
hypotheses. -/
theorem hMsgSLContract_of (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) : HMsgSLContract (GF := GF) :=
  fun r pk root r1 pk1 root1 dr dpk drt smsgs slices msgs dqMsgs dqMsg hlen =>
    wpHMsgSL K KS E hR r pk root r1 pk1 root1 dr dpk drt smsgs slices msgs dqMsgs dqMsg hlen

/-- **`hMsgSF` is `H_msg_sf`.** For 16-byte arrays holding `r1`, `pk1` and
`root1` and a slice of byte slices holding `msgs`,
`hMsgSF(r, pk, root, h, i, msgs)` returns `hMsgSf r1 pk1 root1 h i msgs.flatten`
and gives everything back. -/
def HMsgSFContract : Prop :=
  ∀ (r pk root : Loc) (r1 pk1 root1 : List UInt8) (dr dpk drt : DFrac) (h : w8) (i : w64)
    (smsgs : GoSlice) (slices : List GoSlice) (msgs : List (List w8)) (dqMsgs dqMsg : DFrac),
    slices.length = msgs.length →
    {{ (sha256Pkg ∗ r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) : IProp GF) }}
      (App (App (App (App (App (App (Val (@! hMsgSF)) (Val #r)) (Val #pk)) (Val #root))
        (Val #h)) (Val #i)) (Val #smsgs))
    {{ RET #(array.mk 32 (ofU8 (BtcLean.Shrincs.hMsgSf r1 pk1 root1 h.toNat i.toNat
          (toU8 msgs.flatten))) : GoArray w8 32);
        r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) }}

/-- `HMsgSFContract` holds under the SHRINCS code assumptions and the SHA-256
hypotheses. -/
theorem hMsgSFContract_of (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG)) : HMsgSFContract (GF := GF) :=
  fun r pk root r1 pk1 root1 dr dpk drt h i smsgs slices msgs dqMsgs dqMsg hlen =>
    wpHMsgSF K KS E hR r pk root r1 pk1 root1 dr dpk drt h i smsgs slices msgs dqMsgs dqMsg hlen

/-- **`digestMessage` is `slh_dsa_digest_message`.** For 16-byte arrays
holding `r1`, `pk1` and `root1` and a slice of byte slices holding `msgs`,
`digestMessage(r, pk, root, msgs)` returns the FORS digest, tree index and leaf
index of `slhDsaDigestMessage r1 pk1 root1 msgs.flatten` and gives everything
back. -/
def DigestMessageContract : Prop :=
  ∀ (r pk root : Loc) (r1 pk1 root1 : List UInt8) (dr dpk drt : DFrac)
    (smsgs : GoSlice) (slices : List GoSlice) (msgs : List (List w8)) (dqMsgs dqMsg : DFrac),
    slices.length = msgs.length →
    {{ (sha256Pkg ∗ r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) : IProp GF) }}
      (App (App (App (App (Val (@! digestMessage)) (Val #r)) (Val #pk)) (Val #root)) (Val #smsgs))
    {{ RET (PairV (PairV
          #(array.mk 17 (ofU8 (BtcLean.Shrincs.slhDsaDigestMessage r1 pk1 root1
            (toU8 msgs.flatten)).1) : GoArray w8 17)
          #(BitVec.ofNat 64 (BtcLean.Shrincs.slhDsaDigestMessage r1 pk1 root1
            (toU8 msgs.flatten)).2.1))
          #(BitVec.ofNat 32 (BtcLean.Shrincs.slhDsaDigestMessage r1 pk1 root1
            (toU8 msgs.flatten)).2.2));
        r ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) ∗
        pk ↦{dpk} (array.mk 16 (ofU8 pk1) : GoArray w8 16) ∗
        root ↦{drt} (array.mk 16 (ofU8 root1) : GoArray w8 16) ∗
        smsgs ↦*{dqMsgs} slices ∗
        ([∗list] p ∈ slices.zip msgs, p.1 ↦*{dqMsg} p.2) }}

/-- `DigestMessageContract` holds under the SHRINCS code assumptions and the
SHA-256 hypotheses. -/
theorem digestMessageContract_of (K : ShrincsCode) (KS : Sha256Code)
    (E : GenericSha256Executed) (hR : RecordApprovedSpec (GF := GF) (hG := hG)) :
    DigestMessageContract (GF := GF) :=
  fun r pk root r1 pk1 root1 dr dpk drt smsgs slices msgs dqMsgs dqMsg hlen =>
    wpDigestMessage K KS E hR r pk root r1 pk1 root1 dr dpk drt smsgs slices msgs dqMsgs dqMsg
      hlen

end
end ShrincsGo
end Perennial
