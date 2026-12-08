import Shrincs.WotsPubKey
import Shrincs.LeafSelect

/-!
  # WOTS public-key generation

  `wotsTWPubKey(skSeed, layer, tree, keypair)` and
  `wotsCPubKey(skSeed, height, index, s)` derive each chain's secret start
  with `prf` under the chain's PRF address, run the chain through all 15
  steps, copy the tips into a byte array and compress them with `tweak`.
  This module proves they return the spec's `wotsTwPubkeyGen` and
  `wotsCPubkeyGen`. The WOTS+C PRF address carries the tree's shape and
  depth, which Go reads from the `Structure` argument: the shape flag is
  `s.balanced()`, so the spec's `treeBalanced` is whether the shape is 1.

  The copy `copy(tips[i*n:], tip[:])` slices an array with a `uint32` bound,
  so both triples take `SliceU32Semantics`, as the key recovery from a
  signature does.

  Checked claims:
  - `wpWotsTWPubKey`: the result is `wotsTwPubkeyGen sk pkSeed layer tree
    keypair`.
  - `wpWotsCPubKey`: the result is `wotsCPubkeyGen sk pkSeed height index
    (shape = 1) depth`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The tip of WOTS-TW chain `i` of keypair `keypair`: the chain run from its
PRF-derived secret start through all 15 steps. -/
def wotsTwGenTip (sk pkSeed : List UInt8) (layer tree keypair i : Nat) : List UInt8 :=
  BtcLean.Shrincs.wotsTwChainIter
    (BtcLean.Shrincs.prf pkSeed sk (.wotsTwPrf layer tree keypair i)) 0 15 pkSeed layer tree
    keypair i

/-- The tip of WOTS+C chain `i` of the FXMSS leaf `(height, index)`: the chain
run from its PRF-derived secret start through all 15 steps. -/
def wotsCGenTip (sk pkSeed : List UInt8) (height index : Nat) (balanced : Bool) (depth i : Nat) :
    List UInt8 :=
  BtcLean.Shrincs.wotsCChainIter
    (BtcLean.Shrincs.prf pkSeed sk (.wotsCPrf height index balanced depth i)) 0 15 pkSeed height
    index i

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`wotsTWPubKey` is the spec's WOTS-TW key generation.** On a hasher keyed
to `pkSeed`, `t.wotsTWPubKey(skSeed, layer, tree, keypair)` for a 16-byte
secret seed `sk` returns `wotsTwPubkeyGen sk pkSeed layer tree keypair`, and
gives the hasher and the seed back. -/
theorem wpWotsTWPubKey (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics) (t : Loc)
    (pkSeed : List UInt8) (skSeed : Loc) (sk : List UInt8) (dk : DFrac)
    (layer : w8) (tree : w64) (keypair : w32) (hsk : sk.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsTWPubKey"))
        (Val #skSeed)) (Val #layer)) (Val #tree)) (Val #keypair))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.wotsTwPubkeyGen sk pkSeed
          layer.toNat tree.toNat keypair.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := HS.low; have := HS.high; have := HS.lowArray
  iintro %Φ ⟨#Hpkg, Hr, Hsk⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  set tip := fun i => wotsTwGenTip sk pkSeed layer.toNat tree.toNat keypair.toNat i with htip
  ihave IH : iprop(∃ (r iv : w32),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "i" ∷ i_ptr ↦ iv ∗
      "tips" ∷ tips_ptr ↦ (array.mk 560 (ofU8 (BtcLean.Shrincs.concat
          ((List.range r.toNat).map tip)) ++ List.replicate (560 - 16 * r.toNat) (W8 0)) :
          GoArray w8 560) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "Hsk" ∷ skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
      "%Hr" ∷ ⌜r.toNat ≤ 35⌝) $$ [«$range_i» i tips Hr Hsk]
  · iexists _, _
    iframe
    rw [show (zero_val w32 : w32).toNat = 0 from rfl]
    simp only [List.range_zero, List.map_nil, BtcLean.Shrincs.concat, List.flatten_nil, ofU8,
      Nat.mul_zero, Nat.sub_zero, List.nil_append]
    iframe
    ipureintro; omega
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W32 35)
  · have hr : r.toNat < 35 := by simpa [uint.Z] using hlt
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    wp_apply wpWotsTWPRFAddr K layer tree keypair r
    wp_apply wpPrfRep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) skSeed sk dk hsk
      $$ [Hr adrs Hsk] as ⟨Hr, Ha, Hsk⟩
    · iframe
    have hprf := BtcLean.Shrincs.prf_length pkSeed sk
      (.wotsTwPrf layer.toNat tree.toNat keypair.toNat r.toNat)
    wp_apply wpWotsTWChain marshaled H t pkSeed _ (W32 0) (W32 15) layer tree keypair r hprf
      $$ [Hr] as Hr
    · iframe
    rw [uint_mul16 r (by omega)]
    have hlo := sint_W64_nat (16 * r.toNat) (by omega)
    have h560 : sint.Z (W64 560) = 560 := rfl
    have hb2 : 0 ≤ sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ∧
        sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ≤ sint.Z (W64 560) ∧
        sint.Z (W64 560) ≤ 560 := by
      rw [hlo, h560]; omega
    simp only [hb2, _root_.and_self, ↓reduceIte]
    wp_auto
    have htipeq : BtcLean.Shrincs.wotsTwChainIter
        (BtcLean.Shrincs.prf pkSeed sk (.wotsTwPrf layer.toNat tree.toNat keypair.toNat r.toNat))
        0 15 pkSeed layer.toNat tree.toNat
        keypair.toNat r.toNat = tip r.toNat := rfl
    rw [htipeq]
    have hlen : ∀ i, (tip i).length = 16 := fun i =>
      BtcLean.Shrincs.wotsTwChainIter_length (BtcLean.Shrincs.prf_length ..) ..
    have hPall : ∀ p ∈ (List.range r.toNat).map tip, p.length = 16 := by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, hi, rfl⟩
      exact hlen i
    have hBlen : (ofU8 (BtcLean.Shrincs.concat ((List.range r.toNat).map tip)) ++
        List.replicate (560 - 16 * r.toNat) (W8 0)).length = 560 := by
      simp only [List.length_append, List.length_replicate, ofU8, List.length_map,
        BtcLean.Shrincs.concat_length_of_forall hPall, List.length_range]
      omega
    wp_apply wpCopyArrayInto tips_ptr 560 (16 * r.toNat) _ tip_ptr 16 (ofU8 (tip r.toNat))
      (DFrac.own 1) hBlen (by simp [ofU8, hlen]) (by omega) (by norm_num) $$ [tips tip]
      as %n ⟨tips, tip⟩
    · iframe
    rw [tips_step 560 _ hPall _ r.toNat (by omega) (by simp)]
    wp_for_post
    iframe
    iexists (r + W32 1), r
    have hr1 : (r + W32 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]; omega
    rw [hr1, List.range_succ, List.map_append, List.map_singleton]
    iframe
    ipureintro; omega
  have hr : r.toNat = 35 := by
    have : ¬ r.toNat < 35 := by simpa [uint.Z] using hlt
    omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hr, show 560 - 16 * 35 = 0 from rfl, List.replicate_zero, List.append_nil]
  have hPall : ∀ p ∈ (List.range 35).map tip, p.length = 16 := by
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    exact BtcLean.Shrincs.wotsTwChainIter_length (BtcLean.Shrincs.prf_length ..) ..
  have hTlen : (BtcLean.Shrincs.concat ((List.range 35).map tip)).length = 560 := by
    rw [BtcLean.Shrincs.concat_length_of_forall hPall]; simp
  wp_apply wpWotsTWCompress marshaled H t pkSeed tips_ptr _ layer tree keypair hTlen
    $$ [Hr tips] as ⟨Hr, tips⟩
  · iframe
  have hspec : BtcLean.Shrincs.wotsTwPubkeyGen sk pkSeed layer.toNat tree.toNat keypair.toNat =
      BtcLean.Shrincs.tSl pkSeed (.wotsTwPk layer.toNat tree.toNat keypair.toNat)
        (BtcLean.Shrincs.concat ((List.range 35).map tip)) := by
    rw [htip]; rfl
  rw [hspec]
  iapply HΦ
  iframe

/-- **`wotsCPubKey` is the spec's WOTS+C key generation.** On a hasher keyed
to `pkSeed`, `t.wotsCPubKey(skSeed, height, index, st)` for a 16-byte secret
seed `sk` returns `wotsCPubkeyGen sk pkSeed height index b depth`, where `b`
says whether the structure's shape is 1 and `depth` is its depth, and gives
the hasher and the seed back. -/
theorem wpWotsCPubKey (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics) (t : Loc)
    (pkSeed : List UInt8) (skSeed : Loc) (sk : List UInt8) (dk : DFrac)
    (height : w8) (index : w64) (st : Structure) (hsk : sk.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCPubKey"))
        (Val #skSeed)) (Val #height)) (Val #index)) (Val #st))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.wotsCPubkeyGen sk pkSeed
          height.toNat index.toNat (decide (st.Shape' = W8 1)) st.Depth'.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := K.structure_type; have := K.shape_type
  have := HS.low; have := HS.high; have := HS.lowArray
  iintro %Φ ⟨#Hpkg, Hr, Hsk⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  set tip := fun i => wotsCGenTip sk pkSeed height.toNat index.toNat (decide (st.Shape' = W8 1))
    st.Depth'.toNat i with htip
  ihave IH : iprop(∃ (r iv : w32),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "i" ∷ i_ptr ↦ iv ∗
      "tips" ∷ tips_ptr ↦ (array.mk 512 (ofU8 (BtcLean.Shrincs.concat
          ((List.range r.toNat).map tip)) ++ List.replicate (512 - 16 * r.toNat) (W8 0)) :
          GoArray w8 512) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "Hsk" ∷ skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
      "%Hr" ∷ ⌜r.toNat ≤ 32⌝) $$ [«$range_i» i tips Hr Hsk]
  · iexists _, _
    iframe
    rw [show (zero_val w32 : w32).toNat = 0 from rfl]
    simp only [List.range_zero, List.map_nil, BtcLean.Shrincs.concat, List.flatten_nil, ofU8,
      Nat.mul_zero, Nat.sub_zero, List.nil_append]
    iframe
    ipureintro; omega
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W32 32)
  · have hr : r.toNat < 32 := by simpa [uint.Z] using hlt
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    wp_apply wpBalancedPtr K s_ptr st _ $$ [s] as s
    · iframe
    wp_apply wpWotsCPRFAddr K height index (decide (st.Shape' = W8 1)) st.Depth' r
    wp_apply wpPrfRep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) skSeed sk dk hsk
      $$ [Hr adrs Hsk] as ⟨Hr, Ha, Hsk⟩
    · iframe
    have hprf := BtcLean.Shrincs.prf_length pkSeed sk
      (.wotsCPrf height.toNat index.toNat (decide (st.Shape' = W8 1)) st.Depth'.toNat r.toNat)
    wp_apply wpWotsCChain marshaled H t pkSeed _ (W32 0) (W32 15) height index r hprf
      $$ [Hr] as Hr
    · iframe
    rw [uint_mul16 r (by omega)]
    have hlo := sint_W64_nat (16 * r.toNat) (by omega)
    have h512 : sint.Z (W64 512) = 512 := rfl
    have hb2 : 0 ≤ sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ∧
        sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ≤ sint.Z (W64 512) ∧
        sint.Z (W64 512) ≤ 512 := by
      rw [hlo, h512]; omega
    simp only [hb2, _root_.and_self, ↓reduceIte]
    wp_auto
    have htipeq : BtcLean.Shrincs.wotsCChainIter
        (BtcLean.Shrincs.prf pkSeed sk (.wotsCPrf height.toNat index.toNat
          (decide (st.Shape' = W8 1)) st.Depth'.toNat r.toNat))
        0 15 pkSeed height.toNat index.toNat r.toNat = tip r.toNat := rfl
    rw [htipeq]
    have hlen : ∀ i, (tip i).length = 16 := fun i =>
      BtcLean.Shrincs.wotsCChainIter_length (BtcLean.Shrincs.prf_length ..) ..
    have hPall : ∀ p ∈ (List.range r.toNat).map tip, p.length = 16 := by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, hi, rfl⟩
      exact hlen i
    have hBlen : (ofU8 (BtcLean.Shrincs.concat ((List.range r.toNat).map tip)) ++
        List.replicate (512 - 16 * r.toNat) (W8 0)).length = 512 := by
      simp only [List.length_append, List.length_replicate, ofU8, List.length_map,
        BtcLean.Shrincs.concat_length_of_forall hPall, List.length_range]
      omega
    wp_apply wpCopyArrayInto tips_ptr 512 (16 * r.toNat) _ tip_ptr 16 (ofU8 (tip r.toNat))
      (DFrac.own 1) hBlen (by simp [ofU8, hlen]) (by omega) (by norm_num) $$ [tips tip]
      as %n ⟨tips, tip⟩
    · iframe
    rw [tips_step 512 _ hPall _ r.toNat (by omega) (by simp)]
    wp_for_post
    iframe
    iexists (r + W32 1), r
    have hr1 : (r + W32 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]; omega
    rw [hr1, List.range_succ, List.map_append, List.map_singleton]
    iframe
    ipureintro; omega
  have hr : r.toNat = 32 := by
    have : ¬ r.toNat < 32 := by simpa [uint.Z] using hlt
    omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hr, show 512 - 16 * 32 = 0 from rfl, List.replicate_zero, List.append_nil]
  have hPall : ∀ p ∈ (List.range 32).map tip, p.length = 16 := by
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    exact BtcLean.Shrincs.wotsCChainIter_length (BtcLean.Shrincs.prf_length ..) ..
  set T := BtcLean.Shrincs.concat ((List.range 32).map tip) with hT
  have hTlen : T.length = 512 := by
    rw [hT, BtcLean.Shrincs.concat_length_of_forall hPall]; simp
  have hTo : (ofU8 T).length = 512 := by simp [ofU8, hTlen]
  have wt := array_window (V := w8) (GF := GF) tips_ptr 512 0 512 (ofU8 T)
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wt
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wt $$ tips with ⟨Hts, Htw⟩
  rw [List.take_of_length_le (by omega : (ofU8 T).length ≤ 512)]
  wp_apply wpWotsCCompress marshaled H t pkSeed _ T (DFrac.own 1) height index (by omega)
    $$ [Hr Hts] as ⟨Hr, Hts⟩
  · iframe
  have hspec : BtcLean.Shrincs.wotsCPubkeyGen sk pkSeed height.toNat index.toNat
      (decide (st.Shape' = W8 1)) st.Depth'.toNat =
      BtcLean.Shrincs.tSf pkSeed (.wotsCPk height.toNat index.toNat) T := by
    rw [hT, htip]; rfl
  rw [hspec]
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
