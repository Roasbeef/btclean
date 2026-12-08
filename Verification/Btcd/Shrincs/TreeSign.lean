import Shrincs.WotsSign
import Shrincs.TreeKeygen
import Shrincs.Xmss

/-!
  # XMSS, hypertree and FORS signing

  `xmssSign` appends a WOTS-TW signature of the message under leaf `keypair`
  and then the nine authentication-path nodes, the sibling at height `j`
  being the root of subtree `(keypair >> j) ^ 1`, computed by `xmssNode`.
  `hypertreeSign` runs `xmssSign` once per layer, bottom first, recovers
  that tree's root from the bytes it just appended with `xmssRootFromSig`,
  and signs that root on the next layer with the parent tree and leaf taken
  from the low and high bits of the tree index.

  `forsSign` splits the digest into ten 13-bit indices with `base2b`, and
  for each tree appends the selected leaf's secret preimage and its
  thirteen authentication-path nodes, each from `forsNode`, which recurses
  like `xmssNode` with FORS addresses.

  The `xmssNode` and `forsNode` triples need the subtree to lie inside the
  32-bit leaf range; `sibling_bound` discharges that for every sibling of a
  32-bit leaf.

  Checked claims:
  - `sibling_bound`: a sibling subtree of a `w`-bit leaf ends within `2 ^ w`.
  - `shr_xor1_u32`: Go's `uint32` sibling index is the spec's.
  - `wpXmssSign`: the appended bytes are `xmssSign msg sk keypair pkSeed layer
    tree`.
  - `wpHypertreeSign`: the appended bytes are `hypertreeSign msg sk pkSeed
    tree leaf`.
  - `wpForsNode`: the result is `forsNode sk index height pkSeed layer tree
    keypair`, for a subtree inside the 32-bit leaf range.
  - `wpForsSign`: the appended bytes are `forsSign digest sk pkSeed layer tree
    keypair`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The sibling `(x >>> j) ^^^ 1` of a node of an `w`-bit index `x` at height
`j < w` heads a subtree whose leaves fit in `w` bits. -/
theorem sibling_bound (x w j : Nat) (hx : x < 2 ^ w) (hj : j < w) :
    (((x >>> j) ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ w := by
  have hw : 2 ^ w = 2 ^ (w - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : x >>> j < 2 ^ (w - j) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← hw]; exact hx
  have h2 : (x >>> j) ^^^ 1 < 2 ^ (w - j) :=
    Nat.xor_lt_two_pow h1 (Nat.one_lt_two_pow (by omega))
  rw [hw]
  exact Nat.mul_le_mul_right _ h2

/-- Go's `uint32` expression `x >> r ^ 1` is `(x >>> r) ^^^ 1` for `r < 32`. -/
theorem shr_xor1_u32 (x : w32) (r : w32) (hr : r.toNat < 32) :
    (x >>> W64 (uint.Z r) ^^^ W32 1).toNat = (x.toNat >>> r.toNat) ^^^ 1 := by
  rw [BitVec.toNat_xor, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
  have : r.toNat % 18446744073709551616 = r.toNat := Nat.mod_eq_of_lt (by omega)
  simp [uint.Z, W64, W32, this]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Go's `xmssSign` appends to the signature slice the spec's `xmssSign` of the
16-byte message under leaf `keypair` of tree `tree` on layer `layer`, and
returns the extended slice. -/
theorem wpXmssSign (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics) (t : Loc)
    (pkSeed : List UInt8) (sig : GoSlice) (bs : List UInt8) (msg : Loc) (m : List UInt8)
    (dm : DFrac) (skSeed : Loc) (sk : List UInt8) (dk : DFrac) (keypair : w32)
    (layer : w8) (tree : w64) (hm : m.length = 16) (hsk : sk.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ sig ↦* ofU8 bs ∗
        ownSliceCap w8 sig (DFrac.own 1) ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"xmssSign"))
        (Val #sig)) (Val #msg)) (Val #skSeed)) (Val #keypair)) (Val #layer)) (Val #tree))
    {{ (s' : GoSlice), RET #s'; s' ↦* ofU8 (bs ++ BtcLean.Shrincs.xmssSign m sk keypair.toNat
          pkSeed layer.toNat tree.toNat) ∗ ownSliceCap w8 s' (DFrac.own 1) ∗
        hasherRep marshaled t pkSeed ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr, Hs, Hcap, Hm, Hsk⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpWotsTWSign marshaled H t pkSeed sig bs msg m dm skSeed sk dk layer tree keypair hm
    hsk $$ [Hr Hs Hcap Hm Hsk] as %s1 ⟨Hs, Hcap, Hr, Hm, Hsk⟩
  · iframe
  set f := fun j => BtcLean.Shrincs.xmssNode sk ((keypair.toNat >>> j) ^^^ 1) j pkSeed layer.toNat
    tree.toNat with hf
  have hflen : ∀ j, (f j).length = 16 := fun j => BtcLean.Shrincs.xmssNode_length ..
  set pre := bs ++ BtcLean.Shrincs.wotsTwSign m sk pkSeed layer.toNat tree.toNat keypair.toNat
    with hpre
  ihave IH : iprop(∃ (r iv : w32) (sg : GoSlice),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "j" ∷ j_ptr ↦ iv ∗ "sig" ∷ sig_ptr ↦ sg ∗
      "Hs" ∷ sg ↦* ofU8 (pre ++ BtcLean.Shrincs.concat ((List.range r.toNat).map f)) ∗
      "Hcap" ∷ ownSliceCap w8 sg (DFrac.own 1) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "Hsk" ∷ skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
      "%Hr" ∷ ⌜r.toNat ≤ 9⌝) $$ [«$range_i» j sig Hs Hcap Hr Hsk]
  · iexists _, _, _
    iframe
    rw [show (zero_val w32 : w32).toNat = 0 from rfl]
    simp only [List.range_zero, List.map_nil, BtcLean.Shrincs.concat, List.flatten_nil,
      List.append_nil]
    iframe
    ipureintro; omega
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W32 9)
  · have hr : r.toNat < 9 := by simpa [uint.Z] using hlt
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hidx := shr_xor1_u32 keypair r (by omega)
    wp_apply wpXmssNode marshaled H HS t pkSeed skSeed sk dk layer tree hsk r.toNat
      (keypair >>> W64 (uint.Z r) ^^^ W32 1) r rfl
      (by rw [hidx]; exact sibling_bound _ 32 _ keypair.isLt (by omega))
      $$ [Hpkg Hr Hsk] as ⟨Hr, Hsk⟩
    · iframe
    rw [hidx]
    wp_apply wpAppendNode _ _ sibling_ptr (f r.toNat) (DFrac.own 1) (hflen _) $$ [Hs Hcap sibling]
      as %s' ⟨Hs, Hcap, sibling⟩
    · iframe
    wp_auto
    wp_for_post
    iframe
    iexists (r + W32 1), r, s'
    have hr1 : (r + W32 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]; omega
    rw [hr1, List.range_succ, List.map_append, List.map_singleton]
    simp only [BtcLean.Shrincs.concat, List.flatten_append, List.flatten_singleton,
      List.append_assoc]
    iframe
    ipureintro; omega
  have hr : r.toNat = 9 := by
    have : ¬ r.toNat < 9 := by simpa [uint.Z] using hlt
    omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hr]
  have hspec : BtcLean.Shrincs.xmssSign m sk keypair.toNat pkSeed layer.toNat tree.toNat =
      BtcLean.Shrincs.wotsTwSign m sk pkSeed layer.toNat tree.toNat keypair.toNat ++
        BtcLean.Shrincs.concat ((List.range 9).map f) := rfl
  rw [hspec, hpre, List.append_assoc]
  iapply HΦ
  iframe

/-- Go's `hypertreeSign` appends to the signature slice the spec's
`hypertreeSign` of the 16-byte message from leaf `leaf` of bottom-layer tree
`tree`, and returns the extended slice. -/
theorem wpHypertreeSign (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics)
    (HC : SliceToNodeContract (GF := GF)) (t : Loc)
    (pkSeed : List UInt8) (sig : GoSlice) (bs : List UInt8) (msg : Loc) (m : List UInt8)
    (dm : DFrac) (skSeed : Loc) (sk : List UInt8) (dk : DFrac) (tree : w64) (leaf : w32)
    (hm : m.length = 16) (hsk : sk.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ sig ↦* ofU8 bs ∗
        ownSliceCap w8 sig (DFrac.own 1) ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"hypertreeSign"))
        (Val #sig)) (Val #msg)) (Val #skSeed)) (Val #tree)) (Val #leaf))
    {{ (s' : GoSlice), RET #s'; s' ↦* ofU8 (bs ++ BtcLean.Shrincs.hypertreeSign m sk pkSeed
          tree.toNat leaf.toNat) ∗ ownSliceCap w8 s' (DFrac.own 1) ∗
        hasherRep marshaled t pkSeed ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr, Hs, Hcap, Hm, Hsk⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  ihave IH : iprop(∃ (r iv : w8) (sg : GoSlice) (P mv : List UInt8) (τ : w64) (ℓ : w32),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "j" ∷ j_ptr ↦ iv ∗ "sig" ∷ sig_ptr ↦ sg ∗
      "m" ∷ m_ptr ↦ (array.mk 16 (ofU8 mv) : GoArray w8 16) ∗
      "tree" ∷ tree_ptr ↦ τ ∗ "leaf" ∷ leaf_ptr ↦ ℓ ∗
      "Hs" ∷ sg ↦* ofU8 (bs ++ P) ∗
      "Hcap" ∷ ownSliceCap w8 sg (DFrac.own 1) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "Hsk" ∷ skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
      "%Hr" ∷ ⌜r.toNat ≤ 5 ∧ mv.length = 16 ∧
        BtcLean.Shrincs.hypertreeSign m sk pkSeed tree.toNat leaf.toNat =
          P ++ BtcLean.Shrincs.hypertreeSignLoop sk pkSeed r.toNat (5 - r.toNat) mv τ.toNat
            ℓ.toNat⌝) $$ [«$range_i» j sig m tree leaf Hs Hcap Hr Hsk]
  · iexists _, _, _, [], m, _, _
    iframe
    simp only [List.append_nil]
    iframe
    ipureintro
    refine ⟨by decide, hm, ?_⟩
    rw [List.nil_append, show (zero_val w8 : w8).toNat = 0 from rfl]
    rfl
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W8 5)
  · have hr : r.toNat < 5 := by simpa [uint.Z] using hlt
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    ihave %Hl0 := ownSlice_len $$ Hs
    wp_apply wpXmssSign marshaled H HS t pkSeed sg (bs ++ P) m_ptr mv (DFrac.own 1) skSeed sk dk
      ℓ r τ Hr.2.1 hsk $$ [Hr Hs Hcap m Hsk] as %s' ⟨Hs, Hcap, Hr', m, Hsk⟩
    · iframe
    set x := BtcLean.Shrincs.xmssSign mv sk ℓ.toNat pkSeed r.toNat τ.toNat with hx
    have hxl : x.length = 704 := BtcLean.Shrincs.xmssSign_length ..
    ihave %Hl1 := ownSlice_len $$ Hs
    ihave %Hcw := ownSliceCap_wf $$ Hcap
    have hl0 : ((bs ++ P).length : Int) = sint.Z sg.len := by
      have e : (ofU8 (bs ++ P)).length = (bs ++ P).length := by simp [ofU8]
      have h1 : (bs ++ P).length = (sint.Z sg.len).toNat := e ▸ Hl0.1
      have := Hl0.2; omega
    have hl1 : ((bs ++ P).length + 704 : Int) = sint.Z s'.len := by
      have e : (ofU8 (bs ++ P ++ x)).length = (bs ++ P).length + 704 := by
        simp [ofU8, hxl]; omega
      have h1 : (bs ++ P).length + 704 = (sint.Z s'.len).toNat := e ▸ Hl1.1
      have := Hl1.2; omega
    have hb : 0 ≤ sint.Z sg.len ∧ sint.Z sg.len ≤ sint.Z s'.len ∧ sint.Z s'.len ≤ sint.Z s'.cap :=
      ⟨by omega, by omega, Hcw.2⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_auto
    have hsplit := ownSlice_slice (GF := GF) (V := w8) sg.len s'.len s' (DFrac.own 1)
      (ofU8 (bs ++ P ++ x)) ⟨by omega, by omega, by omega⟩
    have hn0 : sint.nat sg.len = (bs ++ P).length := by
      change (sint.Z sg.len).toNat = _; omega
    have hn1 : sint.nat s'.len = (bs ++ P).length + 704 := by
      change (sint.Z s'.len).toNat = _; omega
    have hsub : BtcLean.Shrincs.slice (bs ++ P ++ x) (bs ++ P).length
        ((bs ++ P).length + 704) = x := by
      simp only [BtcLean.Shrincs.slice, List.drop_left, Nat.add_sub_cancel_left]
      exact List.take_of_length_le (by omega)
    rw [hn0, hn1, subslice_ofU8, hsub] at hsplit
    icases hsplit.1 $$ Hs with ⟨S1, S2, S3⟩
    wp_apply wpXmssRootFromSig marshaled H HS HC t pkSeed ℓ _ x (DFrac.own 1) m_ptr mv
      (DFrac.own 1) r τ hxl Hr.2.1 $$ [Hr' S2 m] as ⟨Hr', S2, m⟩
    · iframe
    ihave Hs := hsplit.2 $$ [S1 S2 S3]
    · iframe
    wp_for_post
    iframe
    have hr1 : (r + W8 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W8 1 : w8).toNat = 1 from rfl]; omega
    have htv : (τ >>> W64 9).toNat = τ.toNat >>> 9 := by
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]; rfl
    have hlv : (W32 (uint.Z (τ &&& W64 511))).toNat = τ.toNat % 2 ^ 9 := by
      have h1 : (W64 511 : w64).toNat = 2 ^ 9 - 1 := rfl
      have h2 : (τ &&& W64 511).toNat = τ.toNat % 2 ^ 9 := by
        rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
      simp only [W32, uint.Z, h2, BitVec.toNat_ofInt]
      omega
    iexists (r + W8 1), r, s', P ++ x, _, (τ >>> W64 9), (W32 (uint.Z (τ &&& W64 511)))
    rw [← List.append_assoc]
    iframe
    ipureintro
    refine ⟨by omega, ?_, ?_⟩
    · simp only [BtcLean.Shrincs.xmssPubkeyFromSig]
      exact merkleAuthRoot_length _ _ _ _ _ _ (by
        simp [BtcLean.Shrincs.wotsTwPubkeyFromSig])
    · rw [Hr.2.2, hr1, htv, hlv, show 5 - r.toNat = (4 - r.toNat) + 1 by omega,
        show 5 - (r.toNat + 1) = 4 - r.toNat by omega]
      have h2 : BtcLean.Shrincs.sphxXmssHeight = 9 := by decide
      simp only [BtcLean.Shrincs.hypertreeSignLoop, h2, List.append_assoc]
      rw [← hx]
  have hr : r.toNat = 5 := by
    have : ¬ r.toNat < 5 := by simpa [uint.Z] using hlt
    omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hfin : BtcLean.Shrincs.hypertreeSign m sk pkSeed tree.toNat leaf.toNat = P := by
    rw [Hr.2.2, hr]; simp [BtcLean.Shrincs.hypertreeSignLoop]
  rw [hfin]
  iapply HΦ
  iframe

/-- For a hasher keyed to `pkSeed`, a 16-byte secret seed `sk`, and a node
whose subtree's leaf indices `index * 2 ^ height` to
`(index + 1) * 2 ^ height - 1` fit in `uint32`,
`t.forsNode(skSeed, index, height, layer, tree, keypair)` returns the spec's
`forsNode sk index height pkSeed layer tree keypair` and gives the hasher and
the seed back. -/
theorem wpForsNode (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc)
    (pkSeed : List UInt8) (skSeed : Loc) (sk : List UInt8) (dk : DFrac)
    (layer : w8) (tree : w64) (keypair : w32) (hsk : sk.length = 16) (n : Nat) :
    ∀ (index height : w32), height.toNat = n → (index.toNat + 1) * 2 ^ n ≤ 2 ^ 32 →
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"forsNode"))
        (Val #skSeed)) (Val #index)) (Val #height)) (Val #layer)) (Val #tree)) (Val #keypair))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.forsNode sk index.toNat height.toNat pkSeed
          layer.toNat tree.toNat keypair.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  induction n with
  | zero =>
    intro index height hh hi
    obtain rfl : height = W32 0 := BitVec.eq_of_toNat_eq hh
    iintro %Φ ⟨#Hpkg, Hr, Hsk⟩ HΦ
    wp_method_call
    wp_call
    wp_auto
    wp_apply wpForsPRFAddr K layer tree keypair index
    wp_apply wpPrfRep marshaled H t pkSeed prfAdrs_ptr _ (DFrac.own 1) skSeed sk dk hsk
      $$ [Hr prfAdrs Hsk] as ⟨Hr, Ha, Hsk⟩
    · iframe
    wp_auto
    wp_apply wpForsTreeAddr K layer tree keypair (W32 0) index
    wp_apply wpFRep marshaled H t pkSeed leafAdrs_ptr _ (DFrac.own 1) sk_ptr _ (DFrac.own 1)
      (BtcLean.Shrincs.prf_length ..) $$ [Hr leafAdrs sk] as ⟨Hr, Hl, Hs⟩
    · iframe
    rw [show (W32 0 : w32).toNat = 0 from rfl]
    simp only [BtcLean.Shrincs.forsNode, BtcLean.Shrincs.forsSkGen]
    iapply HΦ
    iframe
  | succ n ih =>
    intro index height hh hi
    have hne : height ≠ W32 0 := fun h => by subst h; simp at hh
    iintro %Φ ⟨#Hpkg, Hr, Hsk⟩ HΦ
    wp_method_call
    wp_call
    wp_auto
    simp only [hne, decide_false]
    wp_auto
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hi2 : (2 * index.toNat + 2) * 2 ^ n ≤ 2 ^ 32 := by
      rw [pow_succ] at hi; nlinarith
    have hlt : 2 * index.toNat + 1 < 2 ^ 32 := by nlinarith
    have hsub : (height - W32 1).toNat = n := by
      rw [BitVec.toNat_sub, show (W32 1 : w32).toNat = 1 from rfl]; omega
    have hl := shl1_u32 index (by omega)
    have hr := shl1_add1_u32 index hlt
    wp_apply ih (index <<< W64 1) (height - W32 1) hsub (by rw [hl]; nlinarith)
      $$ [Hr Hsk] as ⟨Hr, Hsk⟩
    · iframe
    wp_apply ih (index <<< W64 1 + W32 1) (height - W32 1) hsub (by rw [hr]; nlinarith)
      $$ [Hr Hsk] as ⟨Hr, Hsk⟩
    · iframe
    wp_apply wpForsTreeAddr K layer tree keypair height index
    wp_apply wpH2Rep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) left_ptr right_ptr _ _
      (DFrac.own 1) (DFrac.own 1) (BtcLean.Shrincs.forsNode_length ..)
      (BtcLean.Shrincs.forsNode_length ..) $$ [Hr adrs left right] as ⟨Hr, Ha, Hl, Hrt⟩
    · iframe
    rw [hl, hr, hsub, hh]
    have hspec : BtcLean.Shrincs.forsNode sk index.toNat (n + 1) pkSeed layer.toNat tree.toNat
          keypair.toNat =
        BtcLean.Shrincs.hashH pkSeed
          (.forsTree layer.toNat tree.toNat keypair.toNat (n + 1) index.toNat)
          (BtcLean.Shrincs.forsNode sk (2 * index.toNat) n pkSeed layer.toNat tree.toNat
              keypair.toNat ++
            BtcLean.Shrincs.forsNode sk (2 * index.toNat + 1) n pkSeed layer.toNat tree.toNat
              keypair.toNat) := by
      simp only [BtcLean.Shrincs.forsNode, Nat.shiftLeft_eq, pow_one, Nat.mul_comm]
    rw [hspec]
    iapply HΦ
    iframe

/-- Go's `forsSign` appends to the signature slice the spec's `forsSign` of
the digest held by the digest slice, for FORS key `keypair` of tree `tree` on
layer `layer`, and returns the extended slice. -/
theorem wpForsSign (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics) (t : Loc)
    (pkSeed : List UInt8) (sig : GoSlice) (bs : List UInt8) (digest : GoSlice)
    (dg : List UInt8) (dd : DFrac) (skSeed : Loc) (sk : List UInt8) (dk : DFrac)
    (layer : w8) (tree : w64) (keypair : w32) (hsk : sk.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ sig ↦* ofU8 bs ∗
        ownSliceCap w8 sig (DFrac.own 1) ∗ digest ↦*{dd} ofU8 dg ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"forsSign"))
        (Val #sig)) (Val #digest)) (Val #skSeed)) (Val #layer)) (Val #tree)) (Val #keypair))
    {{ (s' : GoSlice), RET #s'; s' ↦* ofU8 (bs ++ BtcLean.Shrincs.forsSign dg sk pkSeed
          layer.toNat tree.toNat keypair.toNat) ∗ ownSliceCap w8 s' (DFrac.own 1) ∗
        hasherRep marshaled t pkSeed ∗ digest ↦*{dd} ofU8 dg ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := HS.low; have := HS.high; have := HS.lowArray
  iintro %Φ ⟨#Hpkg, Hr, Hs, Hcap, Hd, Hsk⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  have wi := array_window (V := w32) (GF := GF) idx_ptr 10 0 10 (zero_val (GoArray w32 10)).arr
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wi
  icases wi $$ idx with ⟨His, Hiw⟩
  rw [show sint.Z (W64 0) = 0 from rfl]
  wp_apply wpBase2b K _ _ dd (W64 13) _ (List.take 10 (zero_val (GoArray w32 10)).arr)
    (by decide) (by decide) $$ [Hd His] with ⟨Hd, His⟩
  · iframe
  rw [TxscriptCrypto.toU8_ofU8,
    show (List.take 10 (List.replicate 10 (zero_val w32))).length = 10 by simp]
  set D := BtcLean.Shrincs.base2b dg 13 10 with hD
  have hDlen : D.length = 10 := BtcLean.Shrincs.base2b_length ..
  have hDlt : ∀ d ∈ D, d < 2 ^ 13 := fun d hd => BtcLean.Shrincs.base2b_lt _ _ _ d hd
  ihave Hidx := Hiw $$ %_ %(by simp [hDlen]) His
  rw [show List.drop 10 (zero_val (GoArray w32 10)).arr = [] from rfl, List.append_nil]
  set nodeOf : Nat → Nat → List UInt8 := fun ti j => BtcLean.Shrincs.forsNode sk
    ((ti >>> j) ^^^ 1) j pkSeed layer.toNat tree.toNat keypair.toNat with hnodeOf
  set treeSig : Nat → List UInt8 := fun i =>
    BtcLean.Shrincs.forsSkGen sk pkSeed layer.toNat tree.toNat keypair.toNat
        (i * 2 ^ 13 + D.getD i 0) ++
      BtcLean.Shrincs.concat ((List.range 13).map (nodeOf (i * 2 ^ 13 + D.getD i 0)))
    with htreeSig
  ihave IH : iprop(∃ (r iv : w32) (sg : GoSlice),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "i" ∷ i_ptr ↦ iv ∗ "sig" ∷ sig_ptr ↦ sg ∗
      "Hs" ∷ sg ↦* ofU8 (bs ++ BtcLean.Shrincs.concat ((List.range r.toNat).map treeSig)) ∗
      "Hcap" ∷ ownSliceCap w8 sg (DFrac.own 1) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "Hsk" ∷ skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
      "%Hr" ∷ ⌜r.toNat ≤ 10⌝) $$ [«$range_i» i sig Hs Hcap Hr Hsk]
  · iexists _, _, _
    iframe
    rw [show (zero_val w32 : w32).toNat = 0 from rfl]
    simp only [List.range_zero, List.map_nil, BtcLean.Shrincs.concat, List.flatten_nil,
      List.append_nil]
    iframe
    ipureintro; omega
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W32 10)
  · have hr : r.toNat < 10 := by simpa [uint.Z] using hlt
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hri : sint.Z (W64 (uint.Z r)) = (r.toNat : Int) := by
      have := sint_W64_nat r.toNat (by omega); simpa [uint.Z] using this
    have hib : 0 ≤ sint.Z (W64 (uint.Z r)) ∧ sint.Z (W64 (uint.Z r)) < 10 := by
      rw [hri]; omega
    simp only [hib, _root_.and_self, ↓reduceIte]
    rw [hri]
    have hrD : r.toNat < D.length := by omega
    icases array_acc (V := w32) idx_ptr (r.toNat : Int) _ _ _ (BitVec.ofNat 32 D[r.toNat])
      (by omega) (by simp [List.getElem?_map, List.getElem?_eq_getElem hrD]) $$ Hidx with
      ⟨He, Hidx⟩
    wp_auto
    ihave Hidx := Hidx $$ %_ He
    rw [show ((r.toNat : Int)).toNat = r.toNat from rfl,
      show (array.mk 10 (List.map (fun d => BitVec.ofNat 32 d) D) : GoArray w32 10).arr =
        List.map (fun d => BitVec.ofNat 32 d) D from rfl, ← List.map_set, List.set_getElem_self]
    have hDr : D[r.toNat] < 2 ^ 13 := hDlt _ (List.getElem_mem hrD)
    set leafN := r.toNat * 2 ^ 13 + D.getD r.toNat 0 with hleafN
    have hleaf : (r <<< W64 13 + BitVec.ofNat 32 D[r.toNat]).toNat = leafN := by
      rw [hleafN, List.getD_eq_getElem _ _ hrD]
      have hsh : (r <<< W64 13).toNat = r.toNat * 2 ^ 13 % 2 ^ 32 := by
        rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl
      rw [BitVec.toNat_add, hsh, BitVec.toNat_ofNat]
      omega
    wp_apply wpForsPRFAddr K layer tree keypair (r <<< W64 13 + BitVec.ofNat 32 D[r.toNat])
    rw [hleaf]
    wp_apply wpPrfRep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) skSeed sk dk hsk
      $$ [Hr adrs Hsk] as ⟨Hr, Ha, Hsk⟩
    · iframe
    wp_auto
    wp_apply wpAppendNode _ _ sk_ptr _ (DFrac.own 1) (BtcLean.Shrincs.prf_length ..)
      $$ [Hs Hcap sk] as %s1 ⟨Hs, Hcap, Hk⟩
    · iframe
    wp_auto
    set pre := bs ++ BtcLean.Shrincs.concat ((List.range r.toNat).map treeSig) ++
      BtcLean.Shrincs.forsSkGen sk pkSeed layer.toNat tree.toNat keypair.toNat leafN with hpre
    ihave JH : iprop(∃ (q jv : w32) (sg : GoSlice),
        "qi" ∷ «$range_i_ptr» ↦ q ∗ "j" ∷ j_ptr ↦ jv ∗ "sig" ∷ sig_ptr ↦ sg ∗
        "Hs" ∷ sg ↦* ofU8 (pre ++ BtcLean.Shrincs.concat ((List.range q.toNat).map
          (nodeOf leafN))) ∗
        "Hcap" ∷ ownSliceCap w8 sg (DFrac.own 1) ∗
        "Hr" ∷ hasherRep marshaled t pkSeed ∗
        "Hsk" ∷ skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
        "%Hq" ∷ ⌜q.toNat ≤ 13⌝) $$ [«$range_i» j sig Hs Hcap Hr Hsk]
    · iexists _, _, _
      iframe
      rw [show (zero_val w32 : w32).toNat = 0 from rfl]
      simp only [List.range_zero, List.map_nil, BtcLean.Shrincs.concat, List.flatten_nil,
        List.append_nil, hpre, BtcLean.Shrincs.forsSkGen]
      iframe
      ipureintro; omega
    wp_for JH
    by_cases hqlt : uint.Z q < uint.Z (W32 13)
    · have hq : q.toNat < 13 := by simpa [uint.Z] using hqlt
      simp only [hqlt, _root_.decide_true, ↓reduceIte]
      wp_auto
      have hidx := shr_xor1_u32 (r <<< W64 13 + BitVec.ofNat 32 D[r.toNat]) q (by omega)
      rw [hleaf] at hidx
      wp_apply wpForsNode marshaled H t pkSeed skSeed sk dk layer tree keypair hsk q.toNat
        ((r <<< W64 13 + BitVec.ofNat 32 D[r.toNat]) >>> W64 (uint.Z q) ^^^ W32 1) q rfl
        (by rw [hidx]; exact sibling_bound _ 32 _ (by omega) (by omega))
        $$ [Hr Hsk] as ⟨Hr, Hsk⟩
      · iframe
      rw [hidx]
      wp_apply wpAppendNode _ _ sibling_ptr (nodeOf leafN q.toNat) (DFrac.own 1)
        (BtcLean.Shrincs.forsNode_length ..) $$ [Hs Hcap sibling] as %s' ⟨Hs, Hcap, sibling⟩
      · iframe
      wp_auto
      wp_for_post
      iframe
      iexists (q + W32 1), q, s'
      have hq1 : (q + W32 1).toNat = q.toNat + 1 := by
        rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]; omega
      rw [hq1, List.range_succ, List.map_append, List.map_singleton]
      simp only [BtcLean.Shrincs.concat, List.flatten_append, List.flatten_singleton,
        List.append_assoc]
      iframe
      ipureintro; omega
    have hq : q.toNat = 13 := by
      have : ¬ q.toNat < 13 := by simpa [uint.Z] using hqlt
      omega
    simp only [hqlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_for_post
    iframe
    iexists (r + W32 1), r, sg
    have hr1 : (r + W32 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]; omega
    rw [hr1, List.range_succ, List.map_append, List.map_singleton, hq]
    simp only [BtcLean.Shrincs.concat, List.flatten_append, List.flatten_singleton,
      List.append_assoc, hpre, htreeSig, hleafN]
    iframe
    ipureintro; omega
  have hr : r.toNat = 10 := by
    have : ¬ r.toNat < 10 := by simpa [uint.Z] using hlt
    omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hr]
  have hspec : BtcLean.Shrincs.forsSign dg sk pkSeed layer.toNat tree.toNat keypair.toNat =
      BtcLean.Shrincs.concat ((List.range 10).map treeSig) := rfl
  rw [hspec]
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
