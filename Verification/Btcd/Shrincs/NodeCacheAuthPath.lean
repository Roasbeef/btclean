import Shrincs.CacheRep
import Shrincs.Once
import Shrincs.FxmssAuthPath
import Shrincs.BalancedCacheAuthPath

/-!
  # Stateful authentication from the node cache

  A prescribed layout has either one balanced subtree at its root or a
  fixed map with the two children of each node on its unbalanced spine.
  The signer holds the mutex while reading the map and updating the cache.

  Checked claims:
  - `wpNodeCacheAuthPathWithLock` reads the maps under the cache mutex.
  - `wpNodeCacheAuthPath` appends the specified siblings and returns the
    unlocked cache with the same layout and seeds.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [sync.Assumptions]

/-- The mutex protects the maps, their contents and the other cache fields. -/
noncomputable def cachePayload (st : Structure) (sk pkSeed : List UInt8) (c : Loc) : IProp GF :=
  iprop(∃ nc : nodeCache, structFieldRef nodeCache go!"root" c ↦ nc.root' ∗
    structFieldRef nodeCache go!"fixed" c ↦ nc.fixed' ∗
    structFieldRef nodeCache go!"balanced" c ↦ nc.balanced' ∗
    ⌜c ≠ null⌝ ∗ ⌜nc.mu' = zeroValDef⌝ ∗ cacheMaps st sk pkSeed nc)

/-- A fresh cache splits into its zero mutex and the state that the mutex will protect. -/
theorem ownCache_split (K : ShrincsCode) (CC : CacheCode) (st : Structure)
    (sk pkSeed : List UInt8) (c : Loc) :
    ownCache (GF := GF) st sk pkSeed c ⊣⊢
    (structFieldRef nodeCache go!"mu" c ↦ (zero_val sync.Mutex) ∗
     cachePayload st sk pkSeed c) := by
  unfold ownCache cachePayload
  constructor
  · iintro ⟨%nc, Hc, %hmu, Hmaps⟩
    have fields := nodeCache_fields (GF := GF) K CC c nc
    rw [hmu] at fields
    icases fields.1 $$ Hc with ⟨Hmu, Hroot, Hfixed, Hbalanced, %hn⟩
    iframe Hmu
    iexists nc
    iframe
    ipureintro; exact ⟨hn, hmu⟩
  · iintro ⟨Hmu, %nc, Hroot, Hfixed, Hbalanced, %hn, %hmu, Hmaps⟩
    have fields := nodeCache_fields (GF := GF) K CC c nc
    rw [hmu] at fields
    iexists nc
    iframe Hmaps
    isplitl
    · iapply fields.2; iframe; ipureintro; exact hn
    ipureintro; exact hmu

set_option maxHeartbeats 2400000 in
-- The loop handles both layouts while retaining the lock until the deferred unlock.
/-- The method holds the mutex throughout the path traversal and returns the
protected fields and updated maps at the deferred unlock on both exits. -/
theorem wpNodeCacheAuthPathWithLock
    (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (CC : CacheCode) (c : Loc) (pkSeed : List UInt8) (sig : GoSlice)
    (bs : List UInt8) (pk ls : Loc) (sk : List UInt8) (tp : Loc) (st : Structure)
    (leaf : Leaf) (hv : validStructure st) (hsk : sk.length = 16) (hpk : pkSeed.length = 16)
    (hin : FxmssNodeInRange st leaf.index'.toNat (255 - leaf.depth'.toNat))
    (hbal : st.Shape' = W8 1 → leaf.depth' = st.Depth')
    (P L : IProp GF)
    (acquire : {{ P }}
      (App (Val ((structFieldRef nodeCache go!"mu" c) @!!
        go.GoType.PointerType sync.Mutex.ty @!! go!"Lock")) (Val #()))
      {{ RET #(); L ∗ cachePayload st sk pkSeed c }})
    (release : {{ L ∗ cachePayload st sk pkSeed c }}
      (App (Val ((structFieldRef nodeCache go!"mu" c) @!!
        go.GoType.PointerType sync.Mutex.ty @!! go!"Unlock")) (Val #()))
      {{ RET #(); P }}) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        sig ↦* ofU8 bs ∗ ownSliceCap w8 sig (DFrac.own 1) ∗
        pk ↦□ (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦□ leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        tp ↦□ prescribedTree st ∗ P : IProp GF) }}
      (App (App (App (App (App
        (Val (c @!! go.GoType.PointerType nodeCache.ty @!! go!"authPath"))
        (Val #sig)) (Val #pk)) (Val #ls)) (Val #tp)) (Val #leaf))
    {{ (out : GoSlice), RET #out; P ∗
        out ↦* ofU8 (bs ++ BtcLean.Shrincs.concat ((List.range leaf.depth'.toNat).map fun l =>
          BtcLean.Shrincs.fxmssNode sk ((leaf.index'.toNat >>> l) ^^^ 1)
            (255 - leaf.depth'.toNat + l) pkSeed (decide (st.Shape' = W8 1)) st.Depth'.toNat)) ∗
        ownSliceCap w8 out (DFrac.own 1) }} := by
  have K := H.code
  have := K.node_type; have := K.leafSecret_type; have := K.shape_type; have := K.structure_type
  have := T.tree_type; have := T.treeKind_type; have := T.leaf_type
  have := CC.nodePos_type; have := CC.nodeCache_type; have := CC.subtreeBuild_type
  have := CC.balancedCache_type; have := intoValInjNodePos (GF := GF)
  iintro %Φ ⟨#Hpkg, #Hstarts, #Hends, Hs, Hcap, #Hpk, #Hls, #Htr, Hc⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  wp_apply acquire $$ Hc with ⟨Hmu, Hbody⟩
  unfold cachePayload
  icases Hbody with ⟨%nc, Hroot, Hfixed, Hbalanced, %hn, %hmu, Hmaps⟩
  have hd : leaf.depth'.toNat ≤ 255 := by have := leaf.depth'.isLt; omega
  have ht : leaf.depth'.toNat ≤ st.Depth'.toNat := by have := hin.1; omega
  have mul (x : w8) : W64 (uint.Z x) * W64 16 = W64 ((x.toNat * 16 : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq
    simp only [uint.Z, W64, BitVec.toNat_mul, BitVec.toNat_ofInt]
    push_cast
    have := x.isLt; omega
  rw [mul]
  ihave %Hsl := ownSlice_len $$ Hs
  wp_apply (wp_slice_make2 (V := w8) (st := go.byte.SliceType) (t := go.byte)
    (W64 ((leaf.depth'.toNat * 16 : Nat) : Int))) as %buf ⟨Hbuf, -⟩
  · ipureintro; rw [sint_W64_nat _ (by omega)]; omega
  wp_apply wp_slice_append (V := w8) sig _ _ _ (DFrac.own 1) $$ [Hs Hcap Hbuf]
    as %out ⟨Hs, Hcap, -⟩
  · iframe
  rw [sint_nat_W64_nat _ (by omega)]
  ihave %Hol := ownSlice_len $$ Hs
  ihave %How := ownSlice_wf $$ Hs
  have hl : (ofU8 bs).length = sint.nat sig.len := Hsl.1
  have ho : ((ofU8 bs) ++ List.replicate (leaf.depth'.toNat * 16)
      (zero_val w8)).length = (sint.Z out.len).toNat := Hol.1
  have hl' : (ofU8 bs).length = (sint.Z sig.len).toNat := Hsl.1
  simp only [List.length_append, List.length_replicate, hl'] at ho
  have hcut : 0 ≤ sint.Z sig.len ∧ sint.Z sig.len ≤ sint.Z out.len := by omega
  have hb : 0 ≤ sint.Z sig.len ∧ sint.Z sig.len ≤ sint.Z out.len ∧
      sint.Z out.len ≤ sint.Z out.cap := ⟨hcut.1, hcut.2, How.2⟩
  wp_auto
  simp only [hb, _root_.and_self, ↓reduceIte]
  wp_auto
  have splitOut (suffix : List w8) :=
    ownSlice_split_all (GF := GF) (V := w8) sig.len out (DFrac.own 1) (ofU8 bs ++ suffix) hcut
  simp only [List.take_left' hl, List.drop_left' hl] at splitOut
  icases (splitOut _).1 $$ Hs with ⟨Hpre, Hpath⟩
  set path := slice.slice out w8 sig.len out.len with hpath
  let f := fun l => BtcLean.Shrincs.fxmssNode sk ((leaf.index'.toNat >>> l) ^^^ 1)
    (255 - leaf.depth'.toNat + l) pkSeed (decide (st.Shape' = W8 1)) st.Depth'.toNat
  have hf : ∀ i, (f i).length = 16 := fun _ => BtcLean.Shrincs.fxmssNode_length ..
  ihave IH : iprop(∃ (r : w8) (ix : w64) (tr : Tree),
      "depth" ∷ depth_ptr ↦ r ∗ "index" ∷ index_ptr ↦ ix ∗ "cur" ∷ cur_ptr ↦ tr ∗
      "Hpath" ∷ path ↦* partialPath f leaf.depth'.toNat (leaf.depth'.toNat - r.toNat) ∗
      "Hmaps" ∷ cacheMaps st sk pkSeed nc ∗
      "%Hrng" ∷ ⌜r.toNat ≤ leaf.depth'.toNat⌝ ∗
      "%Hcursor" ∷ ⌜r.toNat < leaf.depth'.toNat →
        ix = W64 0 ∧ tr.kind' = st.Shape' ∧ tr.depth'.toNat = st.Depth'.toNat - r.toNat ∧
        (st.Shape' = W8 1 → r = W8 0)⌝) $$ [depth index cur Hpath Hmaps]
  · iexists _, _, _
    iframe
    rw [show (W8 0 : w8).toNat = 0 from rfl]
    simp only [Nat.sub_zero, partialPath, List.drop_of_length_le (by simp :
      (List.range leaf.depth'.toNat).length ≤ leaf.depth'.toNat), List.map_nil,
      BtcLean.Shrincs.concat, List.flatten_nil, ofU8, List.append_nil, path]
    iframe
    isplit
    · ipureintro; omega
    ipureintro; intro _; exact ⟨rfl, rfl, rfl, fun _ => trivial⟩
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z leaf.depth'
  · have hr : r.toNat < leaf.depth'.toNat := by simp only [uint.Z] at hlt; omega
    obtain ⟨rfl, hkind, hdepth, hroot⟩ := Hcursor hr
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    unfold cacheMaps
    icases Hmaps with ⟨%fixed, %balanced, Hf, Hb, Hdata⟩
    by_cases hshape : st.Shape' = W8 1
    · have he := hbal hshape
      have hne : st.Depth' ≠ W8 0 := by
        intro h; rw [he, h, show (W8 0 : w8).toNat = 0 from rfl] at hr; omega
      obtain rfl := hroot hshape
      simp only [hkind, hshape, hne, _root_.decide_true, ↓reduceIte, ne_eq,
        not_false_eq_true, _root_.and_self]
      wp_auto
      icases Hdata with ⟨%bc, %hbc, Hbc⟩
      wp_apply wp_map_lookup1 _ _ _ balanced (nodePos.mk (W8 0) (W64 0)) (DFrac.own 1)
        $$ Hb with Hb
      rw [hbc, Option.getD_some]
      have hi : leaf.index'.toNat < 2 ^ st.Depth'.toNat := by
        have hi := hin.2.2.1 hshape
        rwa [show 255 - (255 - leaf.depth'.toNat) = st.Depth'.toNat by rw [he]; omega] at hi
      have hD : st.Depth'.toNat ≤ 32 := by
        rcases hv with h | h
        · exact absurd (h.symm.trans hshape) (by decide : W8 0 ≠ W8 1)
        exact h.2
      wp_apply wpBalancedCacheAuthPath H M HP PL CC pkSeed pk ls sk st bc path
        leaf.index' hshape hD hi hsk hpk $$ [Hbc Hpath] as ⟨Hbc, Hpath⟩
      · iframe Hstarts Hends Hpk Hls
        simp only [show (W8 0 : w8).toNat = 0 from rfl, Nat.sub_zero, partialPath,
          List.drop_of_length_le (by simp : (List.range st.Depth'.toNat).length ≤
            st.Depth'.toNat), List.map_nil, BtcLean.Shrincs.concat, List.flatten_nil,
          ofU8, List.append_nil, he]
        iframe
      iapply wp_for_post_break
      wp_auto
      wp_apply release $$ [Hmu Hroot Hfixed Hbalanced Hf Hb Hbc] as Hc
      · iframe Hmu
        unfold cachePayload
        iexists nc
        iframe Hroot Hfixed Hbalanced
        isplit
        · ipureintro; exact hn
        isplit
        · ipureintro; exact hmu
        unfold cacheMaps
        iexists fixed, balanced
        iframe Hf Hb
        rw [ite_eq_left ⟨hshape, hne⟩]
        iexists bc
        iframe
        ipureintro; exact hbc
      ihave Hs := (splitOut _).2 $$ [Hpre Hpath]
      · iframe
      iapply HΦ
      rw [show ∀ z, ofU8 (bs ++ z) = ofU8 bs ++ ofU8 z from fun _ => List.map_append ..]
      simp only [he]
      iframe Hc Hs Hcap
    · simp only [hkind, hshape, decide_false, _root_.false_and, ↓reduceIte]
      wp_auto
      icases Hdata with %hrows
      have hu := hin.2.2.2 hshape
      have h0 := hv.resolve_right (fun h => hshape h.1)
      wp_apply wpChildren T cur_ptr tr _ (Or.inl (hkind.trans h0)) (by omega)
        $$ [cur] as cur
      · iframe
      let k := leaf.depth'.toNat - r.toNat - 1
      have hke : leaf.depth'.toNat - r.toNat = k + 1 := by unfold k; omega
      have hk : k < leaf.depth'.toNat := by omega
      have hr1 : (r + W8 1).toNat = r.toNat + 1 := by
        rw [BitVec.toNat_add, show (W8 1 : w8).toNat = 1 from rfl]; omega
      have hk8 : (leaf.depth' - r - W8 1).toNat = k := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub, show (W8 1 : w8).toNat = 1 from rfl]; omega
      have hk64 : (W64 (uint.Z (leaf.depth' - r - W8 1))).toNat = k := by
        simp only [W64, uint.Z, BitVec.toNat_ofInt, hk8]; omega
      have hh : 255 - (r.toNat + 1) = 255 - leaf.depth'.toNat + k := by omega
      have hix := Nat.le_trans (Nat.shiftRight_le leaf.index'.toNat k) hu
      have hbit := shiftRight_u64 leaf.index' (W64 (uint.Z (leaf.depth' - r - W8 1)))
      rw [hk64] at hbit
      ihave %Hplen := ownSlice_len $$ Hpath
      ihave %Hpwf := ownSlice_wf $$ Hpath
      have hplen : (partialPath f leaf.depth'.toNat (leaf.depth'.toNat - r.toNat)).length =
          (sint.Z path.len).toNat := Hplen.1
      rw [partialPath_length f hf _ _ (by omega)] at hplen
      have hbd : 0 ≤ sint.Z (W64 ((k * 16 : Nat) : Int)) ∧
          sint.Z (W64 ((k * 16 : Nat) : Int)) ≤ sint.Z path.len ∧
          sint.Z path.len ≤ sint.Z path.cap := by
        rw [sint_W64_nat _ (by omega)]; omega
      have hdw : W8 ((r.toNat + 1 : Nat) : Int) = r + W8 1 := by
        apply BitVec.eq_of_toNat_eq
        rw [hr1, W8, BitVec.toNat_ofInt]; omega
      have rows := hrows (r.toNat + 1) (by omega) (by omega)
      rw [hdw, hh] at rows
      rw [show (W64 0 : w64) <<< W64 1 = W64 0 from rfl,
        show (W64 0 : w64) + W64 1 = W64 1 from rfl]
      by_cases hone : leaf.index'.toNat >>> k = 1
      · have hs : leaf.index' >>> W64 (uint.Z (leaf.depth' - r - W8 1)) = W64 1 :=
          BitVec.eq_of_toNat_eq (hbit.trans hone)
        have hk0 : k = 0 := by
          by_contra hn0
          have := Nat.shiftRight_eq_zero leaf.index'.toNat k
            (lt_of_le_of_lt hu (Nat.one_lt_two_pow (by omega)))
          omega
        simp only [hs, show (W64 1 : w64) &&& W64 1 = W64 1 from rfl, _root_.decide_true]
        wp_auto
        wp_apply wp_map_lookup1 _ _ _ fixed (nodePos.mk (r + W8 1) (W64 0)) (DFrac.own 1)
          $$ Hf with Hf
        have heq : fixed !! nodePos.mk (r + W8 1) (W64 0) = some (array.mk 16 (ofU8 (f k))) := by
          unfold f
          rw [hone]; exact rows 0 (by omega)
        rw [heq, Option.getD_some, mul, hk8, hke]
        simp only [hbd, _root_.and_self, ↓reduceIte]
        wp_auto
        wp_apply wpWriteSibling path x_ptr f leaf.depth'.toNat k hf hk hd
          $$ [Hpath x] as %n Hpath
        · iframe
        wp_for_post
        iframe
        iexists (r + W8 1), _, _
        iframe depth index cur
        rw [hr1, show leaf.depth'.toNat - (r.toNat + 1) = k by omega]
        iframe
        isplitl [Hf Hb]
        · iexists fixed, balanced; iframe; ipureintro; exact hrows
        isplit
        · ipureintro; omega
        ipureintro; intro hlt; omega
      · have hzero : leaf.index'.toNat >>> k = 0 := by omega
        have hs : leaf.index' >>> W64 (uint.Z (leaf.depth' - r - W8 1)) = W64 0 :=
          BitVec.eq_of_toNat_eq (hbit.trans hzero)
        simp only [hs, show (W64 0 : w64) &&& W64 1 = W64 0 from rfl,
          show (W64 0 : w64) ≠ W64 1 by decide, decide_false]
        wp_auto
        wp_apply wp_map_lookup1 _ _ _ fixed (nodePos.mk (r + W8 1) (W64 1)) (DFrac.own 1)
          $$ Hf with Hf
        have heq : fixed !! nodePos.mk (r + W8 1) (W64 1) = some (array.mk 16 (ofU8 (f k))) := by
          unfold f
          rw [hzero]; exact rows 1 (by omega)
        rw [heq, Option.getD_some, mul, hk8, hke]
        simp only [hbd, _root_.and_self, ↓reduceIte]
        wp_auto
        wp_apply wpWriteSibling path x_ptr f leaf.depth'.toNat k hf hk hd
          $$ [Hpath x] as %n Hpath
        · iframe
        wp_for_post
        iframe
        iexists (r + W8 1), _, _
        iframe depth index cur
        rw [hr1, show leaf.depth'.toNat - (r.toNat + 1) = k by omega]
        iframe
        isplitl [Hf Hb]
        · iexists fixed, balanced; iframe; ipureintro; exact hrows
        isplit
        · ipureintro; omega
        ipureintro; intro _
        refine ⟨rfl, hkind, ?_, False.elim⟩
        change (tr.depth' - W8 1).toNat = _
        rw [BitVec.toNat_sub, show (W8 1 : w8).toNat = 1 from rfl]
        omega
  · have hr : r.toNat = leaf.depth'.toNat := by simp only [uint.Z] at hlt; omega
    simp only [hlt, decide_false]
    cleanup_bool_decide
    wp_auto
    wp_apply release $$ [Hmu Hroot Hfixed Hbalanced Hmaps] as Hc
    · iframe Hmu
      unfold cachePayload
      iexists nc
      iframe
      ipureintro; exact ⟨hn, hmu⟩
    rw [hr, Nat.sub_self]
    simp only [partialPath, Nat.zero_mul, List.replicate_zero, List.nil_append, List.drop_zero]
    ihave Hs := (splitOut _).2 $$ [Hpre Hpath]
    · iframe
    iapply HΦ
    rw [show ∀ z, ofU8 (bs ++ z) = ofU8 bs ++ ofU8 z from fun _ => List.map_append ..]
    iframe Hc Hs Hcap

/-- A cached authentication path appends the same siblings as the recursive
calculation and restores exclusive ownership of the cache. -/
theorem wpNodeCacheAuthPath (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (CC : CacheCode) (c : Loc) (pkSeed : List UInt8) (sig : GoSlice)
    (bs : List UInt8) (pk ls : Loc) (sk : List UInt8) (tp : Loc) (st : Structure)
    (leaf : Leaf) (hv : validStructure st) (hsk : sk.length = 16) (hpk : pkSeed.length = 16)
    (hin : FxmssNodeInRange st leaf.index'.toNat (255 - leaf.depth'.toNat))
    (hbal : st.Shape' = W8 1 → leaf.depth' = st.Depth') :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        sig ↦* ofU8 bs ∗ ownSliceCap w8 sig (DFrac.own 1) ∗
        pk ↦□ (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦□ leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        tp ↦□ prescribedTree st ∗ ownCache st sk pkSeed c : IProp GF) }}
      (App (App (App (App (App
        (Val (c @!! go.GoType.PointerType nodeCache.ty @!! go!"authPath"))
        (Val #sig)) (Val #pk)) (Val #ls)) (Val #tp)) (Val #leaf))
    {{ (out : GoSlice), RET #out; ownCache st sk pkSeed c ∗
        out ↦* ofU8 (bs ++ BtcLean.Shrincs.concat ((List.range leaf.depth'.toNat).map fun l =>
          BtcLean.Shrincs.fxmssNode sk ((leaf.index'.toNat >>> l) ^^^ 1)
            (255 - leaf.depth'.toNat + l) pkSeed (decide (st.Shape' = W8 1)) st.Depth'.toNat)) ∗
        ownSliceCap w8 out (DFrac.own 1) }} := by
  have split := ownCache_split (GF := GF) H.code CC st sk pkSeed c
  refine wpNodeCacheAuthPathWithLock H M HP PL T CC c pkSeed sig bs pk ls sk tp st
    leaf hv hsk hpk hin hbal (ownCache st sk pkSeed c)
    iprop(structFieldRef nodeCache go!"mu" c ↦ lockedMutex) ?_ ?_
  · iintro %Φ Hc HΦ
    icases split.1 $$ Hc with ⟨Hm, Hbody⟩
    wp_apply wpAcquireFresh _ $$ Hm with Hm
    iapply HΦ
    iframe
  · iintro %Φ ⟨Hm, Hbody⟩ HΦ
    wp_apply wpReleaseFresh _ $$ Hm with Hm
    iapply HΦ
    iapply split.2
    iframe

end ShrincsGo
end Perennial
