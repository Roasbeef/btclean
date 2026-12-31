import Shrincs.CacheRep
import Shrincs.UnbalancedNodes
import Shrincs.TreeKeygen
import Shrincs.NewHasher

/-!
  # Construction of the fixed FXMSS cache

  An unbalanced tree has only two nodes at each positive depth. For a
  tree of depth one Go computes both leaves directly. For deeper trees it
  copies the parallel leaf row and the spine into the fixed map.

  Checked claims:
  - `wpCacheBuildFixed` fills every required key and returns the FXMSS root.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts]

private def filled (n : Nat) (D : Nat) (sk pk : List UInt8) (m : GMap nodePos node) : Prop :=
  ∀ d : Nat, 1 ≤ d → d ≤ n → ∀ i : Nat, i ≤ 1 →
    m !! nodePos.mk (W8 (d : Int)) (W64 (i : Int)) = some (array.mk 16 (ofU8
      (BtcLean.Shrincs.fxmssNode sk i (255 - d) pk false D)))

private theorem fillStep (n D : Nat) (sk pk : List UInt8) (m : GMap nodePos node)
    (k : w8) (hk : k.toNat = n + 1) (hm : filled n D sk pk m) :
    filled (n + 1) D sk pk
      (<[nodePos.mk k (W64 1) := array.mk 16 (ofU8
        (BtcLean.Shrincs.fxmssNode sk 1 (255 - (n + 1)) pk false D))]>
       (<[nodePos.mk k (W64 0) := array.mk 16 (ofU8
        (BtcLean.Shrincs.fxmssNode sk 0 (255 - (n + 1)) pk false D))]> m)) := by
  intro d hd hd' i hi
  have hn := k.isLt
  have he : (W8 (d : Int)).toNat = d := by rw [W8, BitVec.toNat_ofInt]; omega
  by_cases h : d = n + 1
  · have heq : W8 (d : Int) = k := BitVec.eq_of_toNat_eq (he.trans (h.trans hk.symm))
    rw [heq, h]
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · rw [GMap.lookup_insert_ne _ _ (by
        intro hc
        exact (by decide : W64 1 ≠ W64 0) (congrArg nodePos.index' hc))]
      exact GMap.lookup_insert ..
    · exact GMap.lookup_insert ..
  have hne : k ≠ W8 (d : Int) := by
    intro hc; rw [hc, he] at hk; omega
  rw [GMap.lookup_insert_ne _ _ (fun hc => hne (congrArg nodePos.depth' hc)),
      GMap.lookup_insert_ne _ _ (fun hc => hne (congrArg nodePos.depth' hc))]
  exact hm d hd (by omega) i hi

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [sync.Assumptions]

omit [sync.Assumptions] in
private theorem wpBuildLeaf (H : HasherHyps (GF := GF) marshaledSha256)
    (HP : SliceToNodePtrContract (GF := GF)) (T : TreeCode) (CC : CacheCode)
    (c t : Loc) (pkSeed : List UInt8) (pk ls : Loc) (sk : List UInt8)
    (dl : DFrac) (st : Structure) (tp : Loc) (tr : Tree) (i : w64)
    (hs : st.Shape' = W8 0) (hd : st.Depth' = W8 1) (hz : tr.depth' = W8 0)
    (hsk : sk.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaledSha256 t pkSeed ∗ chainStartsState ∗ chainEndsState ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗ tp ↦ tr : IProp GF) }}
      (App (App (App (App (App (App (App
        (Val (c @!! go.GoType.PointerType nodeCache.ty @!! go!"build"))
        (Val #t)) (Val #pk)) (Val #ls)) (Val #tp)) (Val #i)) (Val #(W8 1))) (Val #(W8 10)))
    {{ RET (PairV #(array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk i.toNat
          (255 - 1) pkSeed false st.Depth'.toNat)) : node) #interface.nil);
        hasherRep marshaledSha256 t pkSeed ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st }} := by
  have K := H.code
  have := K.node_type; have := K.hasher_type; have := K.leafSecret_type
  have := K.shape_type; have := K.structure_type
  have := T.tree_type; have := T.treeKind_type
  have := CC.nodeCache_type
  iintro %Φ ⟨#Hpkg, Hr, #Hstart, #Hend, Hls, Htr⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  simp only [hz, _root_.decide_true]
  wp_auto
  wp_apply wpWotsCPubKey marshaledSha256 H HP t pkSeed ls sk dl (W8 255 - W8 1) i st hsk
    (Or.inl hs) $$ [Hr Hls] as ⟨Hr, Hls⟩
  · iframe Hstart Hend; iframe
  have hd' : 1 = st.Depth'.toNat := by rw [hd]; rfl
  rw [fxmss_leaf _ _ _ _ _ _ (Or.inl hd') (by decide)]
  simp only [hs, show (W8 0 : w8) ≠ W8 1 by decide, decide_false]
  rw [show (W8 255 - W8 1 : w8).toNat = 255 - 1 from rfl]
  iapply HΦ; iframe

/-- Building the cache on a nonempty unbalanced layout stores both nodes at
each depth and returns the root of the specification tree. -/
theorem wpCacheBuildFixed (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (CC : CacheCode) (c t fm : Loc) (pkSeed : List UInt8) (pk : Loc) (dk : DFrac)
    (ls : Loc) (sk : List UInt8) (dl : DFrac) (st : Structure) (tp : Loc) (dt : DFrac)
    (hs : st.Shape' = W8 0) (hne : st.Depth' ≠ W8 0) (hsk : sk.length = 16)
    (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaledSha256 t pkSeed ∗ chainStartsState ∗ chainEndsState ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗ tp ↦{dt} prescribedTree st ∗
        structFieldRef nodeCache go!"fixed" c ↦ fm ∗
        ownMap fm (DFrac.own 1) (∅ : GMap nodePos node) : IProp GF) }}
      (App (App (App (App (App (App (App
        (Val (c @!! go.GoType.PointerType nodeCache.ty @!! go!"build"))
        (Val #t)) (Val #pk)) (Val #ls)) (Val #tp)) (Val #(W64 0))) (Val #(W8 0))) (Val #(W8 10)))
    {{ RET (PairV #(array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk 0 255 pkSeed false
          st.Depth'.toNat)) : node) #interface.nil);
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗ tp ↦{dt} prescribedTree st ∗
        structFieldRef nodeCache go!"fixed" c ↦ fm ∗
        ∃ m : GMap nodePos node, ownMap fm (DFrac.own 1) m ∗ ⌜fixedRows st sk pkSeed m⌝ }} := by
  have K := H.code
  have := K.node_type; have := K.hasher_type; have := K.leafSecret_type; have := K.address_type
  have := K.shape_type; have := K.structure_type
  have := T.tree_type; have := T.treeKind_type
  have := CC.nodeCache_type; have := CC.nodePos_type; have := CC.balancedCache_type
  have := CC.subtreeBuild_type; have := intoValInjNodePos (GF := GF)
  iintro %Φ ⟨#Hpkg, Hr, #Hstart, #Hend, Hpk, Hls, Htr, Hfm, Hmap⟩ HΦ
  have tf := tree_fields (GF := GF) T tp (prescribedTree st) dt
  simp only [show (prescribedTree st).depth' = st.Depth' from rfl,
    show (prescribedTree st).kind' = st.Shape' from rfl] at tf
  icases tf.1 $$ Htr with ⟨Hkind, Hd, Hsz, Hlast, HL, HR, %Hne⟩
  wp_method_call
  wp_call
  wp_auto
  simp only [hne, decide_false]
  wp_auto
  have hnb : st.Shape' ≠ W8 1 := by rw [hs]; exact (by decide : (W8 0 : w8) ≠ W8 1)
  simp only [hnb, decide_false]
  wp_auto
  simp only [decide_eq_true hs]
  wp_auto
  have hb : 0 < st.Depth'.toNat := by
    by_contra h; exact hne (BitVec.eq_of_toNat_eq (by
      rw [show (W8 0 : w8).toNat = 0 from rfl]; omega))
  have hstart : filled 0 st.Depth'.toNat sk pkSeed ∅ := by
    intro d h1 h2; omega
  by_cases hbig : uint.Z (W8 1) < uint.Z st.Depth'
  · have hD : 1 < st.Depth'.toNat := by
      rw [show uint.Z (W8 1) = 1 from rfl] at hbig; simp only [uint.Z] at hbig; omega
    simp only [hbig, _root_.decide_true]
    wp_auto
    wp_apply wpUnbalancedRows H M HP PL pkSeed pk dk ls sk dl st st.Depth' (W8 0)
      hs (Nat.zero_add _) hsk hpk $$ [Hpk Hls]
      as %leaves %spine ⟨Hpk, Hls, %row, Hspine, %hrow, Hleaves⟩
    · iframe Hstart Hend; iframe
    simp only [show (W8 0 : w8).toNat = 0 from rfl, Nat.zero_add] at hrow ⊢
    ihave %hsl := ownSlice_len $$ Hspine
    ihave %hll := ownSlice_len $$ Hleaves
    have hsp : st.Depth'.toNat < sint.Z spine.len := by
      have hl : row.length = (sint.Z spine.len).toNat := hsl.1
      have := (List.getElem?_eq_some_iff.mp (hrow st.Depth'.toNat le_rfl)).choose
      omega
    have hle : st.Depth'.toNat = sint.Z leaves.len := by
      have hh := hll.1
      simp only [nodeRow, List.length_map, List.length_range] at hh
      change st.Depth'.toNat = (sint.Z leaves.len).toNat at hh
      omega
    ihave IH : iprop(∃ (r prev : w8) (m : GMap nodePos node),
        "ri" ∷ «$range_i_ptr» ↦ r ∗ "k" ∷ k_ptr ↦ prev ∗ "Hmap" ∷ ownMap fm (DFrac.own 1) m ∗
        "%Hrng" ∷ ⌜r.toNat ≤ st.Depth'.toNat⌝ ∗
        "%Hfilled" ∷ ⌜filled r.toNat st.Depth'.toNat sk pkSeed m⌝)
        $$ [«$range_i» k Hmap]
    · iexists _, _, _; iframe; isplit
      · ipureintro; exact Nat.zero_le _
      ipureintro; exact hstart
    wp_for IH
    by_cases hlt : uint.Z r < uint.Z st.Depth'
    · have hr : r.toNat < st.Depth'.toNat := by simp only [uint.Z] at hlt; omega
      simp only [hlt, _root_.decide_true, ↓reduceIte]
      wp_auto
      have hr1 : (r + W8 1).toNat = r.toNat + 1 := by
        rw [BitVec.toNat_add, show (W8 1 : w8).toNat = 1 from rfl]; omega
      have hk1 : sint.Z (W64 (uint.Z (r + W8 1))) = ((r.toNat + 1 : Nat) : Int) := by
        rw [uint.Z, hr1, sint_W64_nat _ (by omega)]
      have hk0 : sint.Z (W64 (uint.Z r)) = (r.toNat : Int) := by word
      have hsidx : 0 ≤ sint.Z (W64 (uint.Z (r + W8 1))) ∧
          sint.Z (W64 (uint.Z (r + W8 1))) < sint.Z spine.len := by omega
      have hlidx : 0 ≤ sint.Z (W64 (uint.Z r)) ∧ sint.Z (W64 (uint.Z r)) < sint.Z leaves.len :=
        by omega
      simp only [hsidx, _root_.and_self, ↓reduceIte]
      rw [hk1]
      let N := fun i => array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk i
        (255 - (r.toNat + 1)) pkSeed false st.Depth'.toNat))
      wp_apply wp_load_slice_index (t := node.ty) spine ((r.toNat + 1 : Nat) : Int)
        _ _ (N 0) (by omega) $$ [Hspine] with Hspine
      · iframe; ipureintro; exact hrow _ (by omega)
      have hs0 : (W64 0 : w64) <<< W64 (uint.Z (r + W8 1)) = W64 0 := by
        rw [BitVec.shiftLeft_eq']; exact BitVec.zero_shiftLeft _
      rw [hs0, show (W8 0 : w8) + r = r from BitVec.zero_add _]
      wp_apply wp_mapInsert nodePos.ty fm m (nodePos.mk (r + W8 1) (W64 0)) (N 0)
        $$ Hmap with Hmap
      simp only [hlidx, _root_.and_self, ↓reduceIte]
      rw [hk0]
      wp_apply wp_load_slice_index (t := node.ty) leaves (r.toNat : Int)
        _ _ (N 1) (by omega) $$ [Hleaves] with Hleaves
      · iframe; ipureintro; exact nodeRowLookup _ _ _ hr
      iStructNamed left
      wp_auto
      rw [show (W64 0 : w64) ||| W64 1 = W64 1 from rfl]
      wp_apply wp_mapInsert nodePos.ty fm _ (nodePos.mk (r + W8 1) (W64 1)) (N 1)
        $$ Hmap with Hmap
      wp_for_post
      iframe
      iexists (r + W8 1), r, _
      iframe
      isplit
      · ipureintro; omega
      ipureintro; rw [hr1]; exact fillStep _ _ _ _ _ _ hr1 Hfilled
    · have hr : r.toNat = st.Depth'.toNat := by simp only [uint.Z] at hlt; omega
      simp only [hlt, decide_false]
      cleanup_bool_decide
      wp_auto
      have hidx : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z spine.len := by
        rw [show sint.Z (W64 0) = 0 from rfl]; omega
      simp only [hidx, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index (t := node.ty) spine (sint.Z (W64 0)) _ _
        (array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk 0 255 pkSeed false st.Depth'.toNat)))
        hidx.1 $$ [Hspine] as -
      · iframe; ipureintro; exact hrow 0 (Nat.zero_le _)
      ihave Htr := tf.2 $$ [Hkind Hd Hsz Hlast HL HR]
      · iframe; ipureintro; exact Hne
      iapply HΦ
      iframe
      ipureintro
      simp only [fixedRows, hnb, decide_false]
      rw [hr] at Hfilled
      exact Hfilled
  · simp only [hbig, decide_false]
    wp_auto
    ihave Htr := tf.2 $$ [Hkind Hd Hsz Hlast HL HR]
    · iframe; ipureintro; exact Hne
    have hd : st.Depth' = W8 1 := by
      apply BitVec.eq_of_toNat_eq
      simp only [uint.Z, show (W8 1 : w8).toNat = 1 from rfl] at hbig ⊢; omega
    wp_apply wpChildren T tp (prescribedTree st) dt (Or.inl hs) hb $$ Htr as Htr
    simp only [hnb, ↓reduceIte, show (W64 0 : w64) <<< W64 1 = W64 0 from rfl,
      show (W8 0 : w8) + W8 1 = W8 1 from rfl]
    wp_apply wpBuildLeaf H HP T CC c t pkSeed pk ls sk dl st l_ptr
      (prescribedTree ⟨st.Shape', st.Depth' - W8 1⟩) (W64 0) hs hd
      (by change st.Depth' - W8 1 = W8 0; rw [hd]; rfl) hsk
      $$ [Hr Hls l] as ⟨Hr, Hls⟩
    · iframe Hstart Hend; iframe
    rw [show (W64 0 : w64) <<< W64 1 + W64 1 = W64 1 from rfl,
      show (W8 0 : w8) + W8 1 = W8 1 from rfl]
    wp_apply wpBuildLeaf H HP T CC c t pkSeed pk ls sk dl st r_ptr
      (zero_val Tree) (W64 1) hs hd rfl hsk $$ [Hr Hls r] as ⟨Hr, Hls⟩
    · iframe Hstart Hend; iframe
    wp_apply wp_mapInsert nodePos.ty fm _ _ _ $$ Hmap with Hmap
    wp_apply wp_mapInsert nodePos.ty fm _ _ _ $$ Hmap with Hmap
    wp_apply wpFxmssTreeAddr K (W8 255 - W8 0) (W64 0)
    wp_apply wpH2Rep marshaledSha256 H t pkSeed adrs_ptr _ (DFrac.own 1) left_ptr right_ptr
      _ _ (DFrac.own 1) (DFrac.own 1) (BtcLean.Shrincs.fxmssNode_length ..)
      (BtcLean.Shrincs.fxmssNode_length ..) $$ [Hr adrs left right] as ⟨Hr, -, -, -⟩
    · iframe
    have hp := fxmss_parent sk pkSeed 0 0 false st.Depth'.toNat
      (Or.inr (by decide)) hb (by have := st.Depth'.isLt; omega)
    rw [show 255 - 0 = (255 : Nat) from rfl] at hp
    rw [hp]
    simp only [show (W8 255 - W8 0 : w8).toNat = 255 from rfl,
      Nat.mul_zero, Nat.zero_add]
    iapply HΦ
    iframe
    ipureintro
    simp only [fixedRows, hnb, decide_false]
    have step := fillStep 0 _ _ _ _ (W8 1) rfl hstart
    have he : st.Depth'.toNat = 1 := congrArg BitVec.toNat hd
    intro d h1 h2
    exact step d h1 (by omega)

end ShrincsGo
end Perennial
