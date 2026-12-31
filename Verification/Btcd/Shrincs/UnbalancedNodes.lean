import Shrincs.FxmssTreeFacts
import Shrincs.WorkerShares
import Shrincs.NewHasher
import Shrincs.WotsKeygen

/-!
  # Computing an unbalanced FXMSS subtree

  For a prescribed unbalanced layout each internal node has index zero.
  The workers compute its right leaves, from the top down, then the
  bottom left leaf. The descending loop needs just the previous spine
  node and the right leaf beside it to establish the next spine entry.

  Checked claims:
  * `wpUnbalancedRows` establishes every entry in the spine and leaf slices.
  * `wpUnbalancedNodes` establishes the root consumed by `fxmssNode`.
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

set_option maxHeartbeats 1800000 in
-- The proof executes both the worker closure and the descending reduction loop.
/-- For the remaining depth of a prescribed unbalanced tree, the Go worker
callback computes its WOTS+C leaves and the fold puts the subtree root in
the first slot of the spine. -/
theorem wpUnbalancedRows (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (pkSeed : List UInt8) (pk : Loc) (dk : DFrac) (ls : Loc) (sk : List UInt8)
    (dl : DFrac) (st : Structure) (part depth : w8)
    (hs : st.Shape' = W8 0) (hd : depth.toNat + part.toNat = st.Depth'.toNat)
    (hsk : sk.length = 16) (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st : IProp GF) }}
      (App (App (App (App (App (Val (@! unbalancedNodes)) (Val #pk)) (Val #ls))
        (Val #part)) (Val #(W64 0))) (Val #depth))
    {{ (leaves spine : GoSlice), RET (PairV #leaves #spine);
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        ∃ (row : List node), spine ↦* row ∗
          ⌜∀ j ≤ part.toNat, row[j]? = some (array.mk 16 (ofU8
            (BtcLean.Shrincs.fxmssNode sk 0 (255 - (depth.toNat + j)) pkSeed false
              st.Depth'.toNat)))⌝ ∗
          leaves ↦* nodeRow part.toNat (fun j => BtcLean.Shrincs.fxmssNode sk 1
            (255 - (depth.toNat + (j + 1))) pkSeed false st.Depth'.toNat) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := K.shape_type; have := K.structure_type; have := K.leafSecret_type
  have := K.unbalancedNodes_unfold
  have hD : st.Depth'.toNat ≤ 255 := by have := st.Depth'.isLt; omega
  set p := part.toNat with hp
  set d := depth.toNat with hdep
  let U := fun i j => BtcLean.Shrincs.fxmssNode sk i (255 - (d + j)) pkSeed false st.Depth'.toNat
  let N := fun k => if k = p then U 0 p else U 1 (k + 1)
  iintro %Φ ⟨#Hpkg, #Hstart, #Hend, Hpk, Hls⟩ HΦ
  wp_func_call
  wp_call
  wp_auto
  iapply wp_fupd
  ipersist ls
  ipersist partDepth
  ipersist depth
  ipersist index
  have hcount : sint.Z (W64 (uint.Z part) + W64 1) = ↑(p + 1) := by word
  let F := fun q : DFrac => (ls ↦{q} leafSecret.mk (array.mk 16 (ofU8 sk)) st : IProp GF)
  obtain ⟨q, eq⟩ := splitWorkers F (p + 1) (by omega) dl
  ihave Hls := eq.1 $$ Hls
  wp_apply PL pk pkSeed dk _ (p + 1) _ (fun i => F (q i)) (fun i => F (q i)) N hcount hpk
    (by omega)
    $$ [Hpk Hls] as %leaves ⟨Hpk, Hls, Hleaves⟩
  · iframe
    imodintro
    iintro %t %k %hk %Ψ Hr Hls HΨ
    wp_auto
    have hb : decide (st.Shape' = W8 1) = false := by
      apply decide_eq_false
      rw [hs]
      exact (by decide : (W8 0 : w8) ≠ W8 1)
    have hn : sint.Z (W64 (uint.Z part)) = p := by word
    by_cases he : k = W64 (uint.Z part)
    · subst k
      simp only [_root_.decide_true]
      wp_auto
      wp_apply wpWotsCPubKey marshaledSha256 H HP t pkSeed ls sk
        (q (sint.Z (W64 (uint.Z part))).toNat) _ _ st hsk (.inl hs)
        $$ [Hr Hls] as ⟨Hr, Hls⟩
      · unfold F; iframe Hstart Hend; iframe
      have hh : (W8 255 - depth - part).toNat = 255 - (d + p) := by
        simp only [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl]; omega
      have hi : (W64 0 <<< W64 (uint.Z part)).toNat = 0 := by simp
      have hn0 : N p = BtcLean.Shrincs.wotsCPubkeyGen sk pkSeed (255 - (d + p)) 0 false
          st.Depth'.toNat := by
        simp only [N, U, ↓reduceIte]
        exact fxmss_leaf _ _ _ _ _ _ (.inl hd) (by omega)
      rw [hn, Int.toNat_natCast, hn0, hh, hi, hb]
      unfold F
      iapply HΨ $$ Hr Hls
    have hlt : (sint.Z k).toNat < p := by
      have : sint.Z k ≠ sint.Z (W64 (uint.Z part)) := fun e => he (BitVec.eq_of_toInt_eq e)
      omega
    simp only [he, decide_false]
    wp_auto
    unfold go.shiftCount
    wp_auto
    simp only [show ¬ sint.Z (k + W64 1) < sint.Z (W64 0) by word, decide_false]
    wp_auto
    wp_apply wpWotsCPubKey marshaledSha256 H HP t pkSeed ls sk (q (sint.Z k).toNat)
      _ _ st hsk (.inl hs) $$ [Hr Hls] as ⟨Hr, Hls⟩
    · unfold F; iframe Hstart Hend; iframe
    have hh : (W8 255 - depth - W8 (sint.Z k) - W8 1).toNat =
        255 - (d + ((sint.Z k).toNat + 1)) := by
      simp only [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl,
        show (W8 1 : w8).toNat = 1 from rfl, W8, BitVec.toNat_ofInt]
      omega
    have hn1 : N (sint.Z k).toNat = BtcLean.Shrincs.wotsCPubkeyGen sk pkSeed
        (255 - (d + ((sint.Z k).toNat + 1))) 1 false st.Depth'.toNat := by
      simp only [N, U, hlt.ne, ↓reduceIte]
      exact fxmss_leaf _ _ _ _ _ _ (.inr ⟨rfl, rfl⟩) (by omega)
    rw [hn1, hh, hb]
    rw [show (W64 0 <<< (k + W64 1) ||| W64 1).toNat = 1 by rw [BitVec.shiftLeft_eq']; simp]
    unfold F
    iapply HΨ $$ Hr Hls
  ihave Hls := eq.2 $$ Hls
  wp_apply wpNewHasher K H.sha H.generic M pk pkSeed dk $$ [Hpk] as %t ⟨Hpk, Hr⟩
  · iframe
  wp_apply wp_slice_make2 (V := node) (st := node.ty.SliceType) (t := node.ty) _
    $$ [] as %sp ⟨Hsp, Hcap⟩
  · ipureintro; omega
  rw [show sint.nat (W64 (uint.Z part) + W64 1) = p + 1 by simp only [sint.nat, hcount]; omega]
  ihave %hleaf := ownSlice_len _ _ _ $$ Hleaves
  ihave %hspine := ownSlice_len _ _ _ $$ Hsp
  ihave %hc := ownSlice_wf _ _ _ $$ Hleaves
  have hllen : sint.Z leaves.len = p + 1 := by
    have hh : (nodeRow (p + 1) N).length = (sint.Z leaves.len).toNat := hleaf.1
    simp only [nodeRow, List.length_map, List.length_range] at hh
    omega
  have hslen : sint.Z sp.len = p + 1 := by
    have hh : (List.replicate (p + 1) (zero_val node)).length = (sint.Z sp.len).toNat := hspine.1
    rw [List.length_replicate] at hh
    omega
  have hpint : sint.Z (W64 (uint.Z part)) = p := by word
  have hb0 : 0 ≤ sint.Z (W64 (uint.Z part)) ∧ sint.Z (W64 (uint.Z part)) < sint.Z leaves.len :=
    ⟨by omega, by omega⟩
  simp only [hb0, _root_.and_self, ↓reduceIte]
  rw [hpint]
  wp_apply wp_load_slice_index (t := node.ty) leaves (p : Int) _ _ (array.mk 16 (ofU8 (N p)))
    (by omega) $$ [Hleaves] with Hleaves
  · iframe; ipureintro; exact nodeRowLookup _ _ _ (by omega)
  have hb1 : 0 ≤ sint.Z (W64 (uint.Z part)) ∧ sint.Z (W64 (uint.Z part)) < sint.Z sp.len :=
    ⟨by omega, by omega⟩
  simp only [hb1, _root_.and_self, ↓reduceIte]
  rw [hpint]
  wp_apply wp_store_slice_index (t := node.ty) sp (p : Int) _ _ $$ [Hsp] with Hsp
  · iframe; ipureintro; simp
  ihave IH : iprop(∃ (k : w64) (row : List node),
      "k" ∷ k_ptr ↦ k ∗ "Hsp" ∷ sp ↦* row ∗ "Hr" ∷ hasherRep marshaledSha256 t pkSeed ∗
      "Hleaves" ∷ leaves ↦* nodeRow (p + 1) N ∗
      "%Hk" ∷ ⌜-1 ≤ sint.Z k ∧ sint.Z k < p ∧ row.length = p + 1 ∧
        ∀ j, (sint.Z k + 1).toNat ≤ j → j ≤ p →
          row[j]? = some (array.mk 16 (ofU8 (U 0 j)))⌝)
      $$ [k Hsp Hr Hleaves]
  · iexists _, _
    iframe
    ipureintro
    have hkm : sint.Z (W64 (uint.Z part) - W64 1) = p - 1 := by word
    rw [hkm, Int.sub_add_cancel, Int.toNat_natCast]
    refine ⟨by omega, by omega, by simp, ?_⟩
    intro j hj hj'
    rw [show j = p by omega]
    simp [N]
  wp_for IH
  by_cases hk : sint.Z (W64 0) ≤ sint.Z k
  · simp only [hk, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hk : 0 ≤ sint.Z k := hk
    set a := (sint.Z k).toNat with ha
    have hap : a < p := by omega
    unfold go.shiftCount
    wp_auto
    simp only [show ¬ sint.Z k < sint.Z (W64 0) by word, decide_false]
    wp_auto
    wp_apply wpFxmssTreeAddr K (W8 255 - depth - W8 (sint.Z k)) _
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    have hbs : 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) < sint.Z sp.len := by omega
    have hbl : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z leaves.len := by omega
    simp only [hbs, _root_.and_self, ↓reduceIte]
    wp_auto
    simp only [hbl, _root_.and_self, ↓reduceIte]
    wp_auto
    have hsp' : row[(sint.Z (k + W64 1)).toNat]? = some (array.mk 16 (ofU8 (U 0 (a + 1)))) := by
      rw [hk1, show a + 1 = (sint.Z k + 1).toNat by omega]
      exact Hk.2.2.2 _ (by omega) (by omega)
    have hl' : (nodeRow (p + 1) N)[(sint.Z k).toNat]? =
        some (array.mk 16 (ofU8 (U 1 (a + 1)))) := by
      rw [nodeRowLookup _ _ _ (by omega), ← ha]
      simp only [N, hap.ne, ↓reduceIte]
    icases ownSlice_elem_acc _ _ sp (DFrac.own 1) _ hbs.1 hsp' $$ Hsp with ⟨L, Hsp⟩
    icases ownSlice_elem_acc _ _ leaves (DFrac.own 1) _ hbl.1 hl' $$ Hleaves with ⟨Rt, Hleaves⟩
    have hu : ∀ i j, (U i j).length = 16 := fun _ _ => BtcLean.Shrincs.fxmssNode_length ..
    wp_apply wpH2Rep marshaledSha256 H t pkSeed adrs_ptr _ (DFrac.own 1) _ _
      (U 0 (a + 1)) (U 1 (a + 1)) (DFrac.own 1) (DFrac.own 1) (hu ..) (hu ..)
      $$ [Hr adrs L Rt] as ⟨Hr, Ha, L, Rt⟩
    · iframe
    ihave Hsp := Hsp $$ %_ L
    ihave Hleaves := Hleaves $$ %_ Rt
    rw [set_of_lookup hsp', set_of_lookup hl']
    have he : U 0 a = BtcLean.Shrincs.hashH pkSeed (.fxmssTree (255 - (d + a)) 0)
        (U 0 (a + 1) ++ U 1 (a + 1)) := by
      unfold U
      rw [← Nat.add_assoc]
      exact fxmss_parent _ _ _ _ _ _ (.inr (by decide)) (by omega) hD
    have hh : (W8 255 - depth - W8 (sint.Z k)).toNat = 255 - (d + a) := by
      simp only [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl, W8, BitVec.toNat_ofInt]
      omega
    have hi : (W64 0 <<< k).toNat = 0 := by rw [BitVec.shiftLeft_eq']; simp
    rw [hh, hi, ← he]
    have hbk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sp.len := by omega
    simp only [hbk, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index (t := node.ty) sp (sint.Z k) _ _ $$ [Hsp] with Hsp
    · iframe; ipureintro; omega
    wp_auto
    wp_for_post
    iframe
    iexists (k - W64 1), _
    iframe
    ipureintro
    have hk1 : sint.Z (k - W64 1) = sint.Z k - 1 := by word
    rw [hk1, Int.sub_add_cancel, ← ha, List.length_set]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro j hj hj'
    by_cases h : j = a
    · subst j; rw [ha, List.getElem?_set_self (by omega)]
    · rw [List.getElem?_set_ne (by omega)]
      exact Hk.2.2.2 _ (by omega) hj'
  have hend : sint.Z k = -1 := by
    have : ¬ 0 ≤ sint.Z k := hk
    omega
  simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hcut : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (uint.Z part)) ∧
      sint.Z (W64 (uint.Z part)) ≤ sint.Z leaves.cap := by
    rw [hpint, show sint.Z (W64 0) = 0 by rfl]
    omega
  simp only [hcut, _root_.and_self, ↓reduceIte]
  wp_auto
  have hsp := ownSlice_split_all (V := node) (GF := GF) (W64 (uint.Z part)) leaves
    (DFrac.own 1) (nodeRow (p + 1) N) ⟨by omega, by omega⟩
  icases hsp.1 $$ Hleaves with ⟨Hfront, -⟩
  have hfront : (nodeRow (p + 1) N).take p = nodeRow p (fun j => U 1 (j + 1)) := by
    simp only [nodeRow, ← List.map_take, List.take_range, min_eq_left (show p ≤ p+1 by omega)]
    apply List.map_congr_left
    intro j hj
    have := List.mem_range.mp hj
    simp only [N, this.ne, ↓reduceIte]
  rw [show sint.nat (W64 (uint.Z part)) = p by simp only [sint.nat, hpint, Int.toNat_natCast],
    hfront]
  imodintro
  unfold F
  iapply HΦ
  iframe Hpk Hls
  iexists row
  iframe
  ipureintro
  intro j hj
  exact Hk.2.2.2 _ (by omega) hj

/-- For the remaining depth of a prescribed unbalanced tree, the Go worker
callback computes its WOTS+C leaves and the fold puts the subtree root in
the first slot of the spine. -/
theorem wpUnbalancedNodes (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (pkSeed : List UInt8) (pk : Loc) (dk : DFrac) (ls : Loc) (sk : List UInt8)
    (dl : DFrac) (st : Structure) (part depth : w8)
    (hs : st.Shape' = W8 0) (hd : depth.toNat + part.toNat = st.Depth'.toNat)
    (hsk : sk.length = 16) (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st : IProp GF) }}
      (App (App (App (App (App (Val (@! unbalancedNodes)) (Val #pk)) (Val #ls))
        (Val #part)) (Val #(W64 0))) (Val #depth))
    {{ (leaves spine : GoSlice), RET (PairV #leaves #spine);
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        ∃ (row : List node), spine ↦* row ∗
          ⌜row[0]? = some (array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk 0
            (255 - depth.toNat) pkSeed false st.Depth'.toNat)))⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hstart, #Hend, Hpk, Hls⟩ HΦ
  wp_apply wpUnbalancedRows H M HP PL pkSeed pk dk ls sk dl st part depth hs hd hsk hpk
    $$ [Hpk Hls] as %leaves %sp ⟨Hpk, Hls, %row, Hsp, %Hrow, -⟩
  · iframe Hstart Hend; iframe
  iapply HΦ
  iframe Hpk Hls
  iexists row
  iframe
  ipureintro
  exact Hrow 0 (Nat.zero_le _)

end
end ShrincsGo
end Perennial
