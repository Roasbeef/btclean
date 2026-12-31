import Shrincs.FxmssSign
import Shrincs.FxmssAuthPath
import Shrincs.LeafSize
import Shrincs.SigningRep
import Shrincs.PrfMsg
import Shrincs.VerifyStateful

/-!
  # Stateful signing

  `sk.signStateful(msg, ctx, leaf)` builds the bound message
  `[0, len(ctx)] ‖ ctx ‖ slRoot ‖ msg` as four slices, takes the randomizer
  `R = prfMsgSF(skPRF, pkSeed, height, index, m)` and the digest
  `hMsgSF(R, pkSeed, sfRoot, height, index, m)`, writes `height ‖ R` and the
  last `leafIndexSize(255 - height)` bytes of the big-endian index into a new
  slice, and appends the FXMSS signature of the digest. The specification
  names this branch of `shrincsSign` here as `statefulSign`. A failed WOTS+C
  grind returns `(nil, ErrGrindExhausted)`.

  The proof first separates the cache call, then specializes to a key
  without a node cache. Go computes
  the height from the selected leaf's depth. It appends the WOTS+C
  signature first and walks the tree only after a successful grind.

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

/-- The signing calculation is shared by both ways to obtain the authentication
path. An installed cache must append the same siblings while preserving its state. -/
theorem wpSignStatefulWithPath (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (C : KeyCode)
    (P : PrfMsgCode) (HM : HmacCode)
    (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (dq : DFrac) (hdq : ✓ dq) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice)
    (hss : skSeed.length = 16) (hsl : slRoot.length = 16) (hpk : pkSeed.length = 16)
    (index : w64) (height : w8) (eG : GoInterface) (heG : eG ≠ interface.nil)
    (hv : validStructure st)
    (hin : FxmssNodeInRange st index.toNat height.toNat)
    (dt : DFrac) (cache : Loc) (R : IProp GF)
    (hpath : cache ≠ null → ∀ (sig : GoSlice) (bs : List UInt8) (pk ls tp : Loc),
      {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
          sig ↦* ofU8 bs ∗ ownSliceCap w8 sig (DFrac.own 1) ∗
          pk ↦{dq} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
          ls ↦{dq} leafSecret.mk (array.mk 16 (ofU8 skSeed)) st ∗
          tp ↦{dq} prescribedTree st ∗ R : IProp GF) }}
        (App (App (App (App (App
          (Val (cache @!! go.GoType.PointerType nodeCache.ty @!! go!"authPath"))
          (Val #sig)) (Val #pk)) (Val #ls)) (Val #tp)) (Val #(⟨index, W8 255 - height⟩ : Leaf)))
      {{ (out : GoSlice), RET #out; R ∗
          out ↦* ofU8 (bs ++ BtcLean.Shrincs.concat ((List.range (W8 255 - height).toNat).map
            fun l => BtcLean.Shrincs.fxmssNode skSeed ((index.toNat >>> l) ^^^ 1)
              (255 - (W8 255 - height).toNat + l) pkSeed (decide (st.Shape' = W8 1))
              st.Depth'.toNat)) ∗ ownSliceCap w8 out (DFrac.own 1) ∗
          pk ↦{dq} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
          ls ↦{dq} leafSecret.mk (array.mk 16 (ofU8 skSeed)) st ∗
          tp ↦{dq} prescribedTree st }}) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        signingRep sk { privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves with
          cache' := cache } dq dt ∗ R ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"signStateful"))
        (Val #msg)) (Val #ctx)) (Val #(⟨index, W8 255 - height⟩ : Leaf)))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        signingRep sk { privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves with
          cache' := cache } dq dt ∗ R ∗
        match statefulSign m c skSeed skPrf pkSeed slRoot sfRoot (decide (st.Shape' = W8 1))
            st.Depth'.toNat index.toNat height.toNat with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 x ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type; have := K.publicKey_type
  have := K.privateKey_type; have := K.structure_type; have := K.shape_type
  have := K.bigEndian_type
  have := K.leafSecret_type; have := T.tree_type; have := T.treeKind_type
  have := T.leaf_type; have := C.cache_type
  iintro %Φ ⟨#Hpkg, #Hfips, #Hstarts, #Hends, Hm, Hc, Hsk, HR, #Hg⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  have hh : W8 255 - (W8 255 - height) = height := by word
  rw [hh]
  wp_apply wpContextPrefix K ctx as %cp Hcp
  imod ownSlice_update_to_dfrac dq _ _ hdq $$ Hcp with Hcp
  icases (signingRep_fields K T C _ _ _ _).1 $$ Hsk with
    ⟨Hsks, Hskp, Hpub, Htree, Hleaf, Hcache, Honce, Hleaves, %Hsknn⟩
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
  obtain ⟨k, hk⟩ : ∃ k, k = (min d 32 + 7) / 8 := ⟨_, rfl⟩
  have hk8 : k ≤ 8 := by omega
  wp_apply wpLeafIndexSize K (W8 255 - height)
  wp_apply wpLeafSignatureSizePtr K T leaf_ptr _ _ $$ [leaf] as leaf
  · iframe
  rw [hdepth, ← hdd, ← hk]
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
  have hp := signingRep_fields (GF := GF) K T C sk
    { privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves with cache' := cache } dq dt
  have hq := publicKey_fields (GF := GF) K (structFieldRef PrivateKey go!"pub" sk)
    (publicKeyOf pkSeed slRoot sfRoot) dq
  simp only [privateKeyMk, publicKeyOf] at hp hq
  rw [hspec]
  have hshape : st.Shape' = W8 0 ∨ st.Shape' = W8 1 := hv.imp id And.left
  rcases hw : BtcLean.Shrincs.wotsCSign DG skSeed pkSeed height.toNat index.toNat
      (decide (st.Shape' = W8 1)) st.Depth'.toNat with err | w
  · wp_apply wpWotsCSign_res marshaledSha256 H HP t pkSeed s3 _ digest_ptr DG (DFrac.own 1)
      _ skSeed dq height index st eG heG hDGl hss hshape _ hw
      $$ [Hr Hs Hcap digest Hleaf] as %s4 %e4 ⟨Hr, Hd, Hleaf, %he, -, -⟩
    · iframe Hstarts Hg; iframe
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨i, rfl⟩ : ∃ i, e4 = GoInterface.ok i := by
      cases e4 with
      | nil => exact absurd rfl heG
      | ok i => exact ⟨i, rfl⟩
    wp_auto
    ihave Hpub := hq.2 $$ [Hpks Hslr Hsfr]
    · iframe; ipureintro; exact Hpknn
    ihave Hsk := hp.2 $$ [Hsks Hskp Hpub Htree Hleaf Hcache Honce Hleaves]
    · iframe; ipureintro; exact Hsknn
    iapply HΦ
    rw [fxmssSign_of_error hw]
    dsimp only [Except.bind]
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  · wp_apply wpWotsCSign_res marshaledSha256 H HP t pkSeed s3 _ digest_ptr DG (DFrac.own 1)
      _ skSeed dq height index st eG heG hDGl hss hshape _ hw
      $$ [Hr Hs Hcap digest Hleaf] as %s4 %e4 ⟨Hr, Hd, Hleaf, %he, Hs, Hcap⟩
    · iframe Hstarts Hg; iframe
    subst he
    wp_auto
    have hback : 255 - (W8 255 - height).toNat = height.toNat := by
      rw [hdepth]; have := height.isLt; omega
    have hin' : FxmssNodeInRange st index.toNat (255 - (W8 255 - height).toNat) := by
      rwa [hback]
    by_cases hcache : cache = null
    case' pos =>
      subst cache
      simp only [_root_.decide_true, Bool.not_true]
      wp_auto
      wp_apply wpFxmssAuthPath H M HP PL T t pkSeed s4 _ _ dq _ skSeed dq _ st dq
        ⟨index, W8 255 - height⟩ hv hss hpk hin' $$ [Hr Hs Hcap Hpks Hleaf Htree]
        as %s5 ⟨Hr, Hs, Hcap, Hpks, Hleaf, Htree⟩
      · iframe Hstarts Hends; iframe
    case' neg =>
      simp only [hcache, decide_false, Bool.not_false]
      wp_auto
      wp_apply hpath hcache s4 _ _ _ _ $$ [Hs Hcap Hpks Hleaf Htree HR]
        as %s5 ⟨HR, Hs, Hcap, Hpks, Hleaf, Htree⟩
      · iframe Hstarts Hends; iframe
      wp_auto
    all_goals
      ihave Hpub := hq.2 $$ [Hpks Hslr Hsfr]
      · iframe; ipureintro; exact Hpknn
      ihave Hsk := hp.2 $$ [Hsks Hskp Hpub Htree Hleaf Hcache Honce Hleaves]
      · iframe; ipureintro; exact Hsknn
      iapply HΦ
      rw [fxmssSign_of_ok hw]
      dsimp only [Except.bind]
      rw [hback, hdepth]
      simp only [BtcLean.Shrincs.fxmssHeight, List.append_assoc, List.nil_append]
      iframe

/-- For a message and context slice holding `m` and `c`, a private key whose
fields hold a prescribed uncached layout, `skSeed`, `skPrf`, `pkSeed`,
a 16-byte `slRoot` and `sfRoot`, a leaf
`(index, height)` in range, and a non-nil `ErrGrindExhausted`,
`sk.signStateful(msg, ctx, leaf)` returns a fresh slice holding the
spec's stateful signature and nil when `statefulSign` succeeds, and `(nil, eG)`
when it fails, and gives every input back. -/
theorem wpSignStateful (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (C : KeyCode)
    (P : PrfMsgCode) (HM : HmacCode)
    (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (dq : DFrac) (hdq : ✓ dq) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice)
    (hss : skSeed.length = 16) (hsl : slRoot.length = 16) (hpk : pkSeed.length = 16)
    (index : w64) (height : w8) (eG : GoInterface) (heG : eG ≠ interface.nil)
    (hv : validStructure st)
    (hin : FxmssNodeInRange st index.toNat height.toNat) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"signStateful"))
        (Val #msg)) (Val #ctx)) (Val #(⟨index, W8 255 - height⟩ : Leaf)))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves ∗
        match statefulSign m c skSeed skPrf pkSeed slRoot sfRoot (decide (st.Shape' = W8 1))
            st.Depth'.toNat index.toNat height.toNat with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 x ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hfips, #Hstarts, #Hends, Hm, Hc, Hsk, #Hg⟩ HΦ
  have ht := wpSignStatefulWithPath H M HP PL T C P HM hoff msg ctx m c dq hdq sk skSeed
    skPrf pkSeed slRoot sfRoot st once leaves hss hsl hpk index height eG heG hv hin
    dq null iprop(True) (fun h => absurd rfl h)
  simp only [signingRep_same] at ht
  iapply ht $$ [Hm Hc Hsk]
  · simp only [privateKeyMk]
    iframe Hpkg Hfips Hstarts Hends Hg; iframe
  inext
  iintro %s %e ⟨Hm, Hc, Hsk, -, Hr⟩
  iapply HΦ
  simp only [privateKeyMk]
  iframe

/-- `wpSignStateful` with the spec's result named `res`, so that callers can
case on it before applying the triple. -/
theorem wpSignStateful_res (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (C : KeyCode)
    (P : PrfMsgCode) (HM : HmacCode)
    (hoff : TxscriptHash.GodebugFips140NotOnly)
    (msg ctx : GoSlice) (m c : List UInt8) (dq : DFrac) (hdq : ✓ dq) (sk : Loc)
    (skSeed skPrf pkSeed slRoot sfRoot : List UInt8) (st : Structure)
    (once : sync.Once) (leaves : GoSlice)
    (hss : skSeed.length = 16) (hsl : slRoot.length = 16) (hpk : pkSeed.length = 16)
    (index : w64) (height : w8) (eG : GoInterface) (heG : eG ≠ interface.nil)
    (hv : validStructure st)
    (hin : FxmssNodeInRange st index.toNat height.toNat)
    (res : Except BtcLean.Shrincs.ShrincsError (List UInt8))
    (hres : statefulSign m c skSeed skPrf pkSeed slRoot sfRoot (decide (st.Shape' = W8 1))
      st.Depth'.toNat index.toNat height.toNat = res) :
    {{ (sha256Pkg ∗ fips140Pkg ∗ chainStartsState ∗ chainEndsState ∗
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves ∗
        globalAddr ErrGrindExhausted ↦□ eG : IProp GF) }}
      (App (App (App (Val (sk @!! go.GoType.PointerType PrivateKey.ty @!! go!"signStateful"))
        (Val #msg)) (Val #ctx)) (Val #(⟨index, W8 255 - height⟩ : Leaf)))
    {{ (s' : GoSlice) (e : GoInterface), RET (PairV #s' #e);
        msg ↦*{dq} ofU8 m ∗ ctx ↦*{dq} ofU8 c ∗
        sk ↦{dq} privateKeyMk skSeed skPrf pkSeed slRoot sfRoot st once leaves ∗
        match res with
        | .ok x => ⌜e = interface.nil⌝ ∗ s' ↦* ofU8 x ∗ ownSliceCap w8 s' (DFrac.own 1)
        | .error _ => ⌜s' = slice.nil ∧ e = eG⌝ }} := by
  have := wpSignStateful H M HP PL T C P HM hoff msg ctx m c dq hdq sk skSeed skPrf pkSeed slRoot
    sfRoot st once leaves hss hsl hpk index height eG heG hv hin
  rw [hres] at this
  exact this

end
end ShrincsGo
end Perennial
