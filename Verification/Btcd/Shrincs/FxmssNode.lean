import Shrincs.TreeKeygen
import Shrincs.FxmssSubtree
import Shrincs.UnbalancedNodes

/-!
  # Recursive FXMSS root computation

  The prescribed layouts use WOTS+C at leaves, parallel folds for short
  balanced parts or long spines, and a recursive split elsewhere.

  Checked claims:
  * `wpFxmssNode` computes the specification node at every in-range position.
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

set_option maxHeartbeats 3200000 in
-- The induction executes the two Go recursions and both subtree folds.
/-- Go computes the specification FXMSS node of a prescribed subtree and
returns ownership of the hasher, public seed, leaf secret and layout. -/
theorem wpFxmssNode (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (t : Loc) (pkSeed : List UInt8) (pk : Loc) (dk : DFrac) (ls : Loc)
    (sk : List UInt8) (dl : DFrac) (st : Structure) (tp : Loc) (tr : Tree) (dt : DFrac)
    (index : w64) (depth : w8) (hv : validStructure st) (hsk : sk.length = 16)
    (hpk : pkSeed.length = 16) (hin : FxmssNodeInRange st index.toNat (255 - depth.toNat))
    (hk : tr.kind' = st.Shape') (hd : tr.depth'.toNat =
      if st.Shape' ≠ W8 1 ∧ index.toNat = 1 then 0 else st.Depth'.toNat - depth.toNat) :
    {{ (sha256Pkg ∗ hasherRep marshaledSha256 t pkSeed ∗ chainStartsState ∗ chainEndsState ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗ tp ↦{dt} tr : IProp GF) }}
      (App (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"fxmssNode"))
        (Val #pk)) (Val #ls)) (Val #tp)) (Val #index)) (Val #depth))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk index.toNat (255 - depth.toNat)
        pkSeed (decide (st.Shape' = W8 1)) st.Depth'.toNat)) : GoArray w8 16);
        hasherRep marshaledSha256 t pkSeed ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗ tp ↦{dt} tr }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := K.shape_type; have := K.structure_type; have := K.leafSecret_type
  have := T.tree_type; have := T.treeKind_type
  have hD : st.Depth'.toNat ≤ 255 := by have := st.Depth'.isLt; omega
  generalize hnum : tr.depth'.toNat = n
  induction n generalizing tp tr dt index depth with
  | zero =>
    have hz : tr.depth' = W8 0 := BitVec.eq_of_toNat_eq hnum
    have hLeaf : depth = st.Depth' ∨ st.Shape' ≠ W8 1 ∧ index.toNat = 1 := by
      have := hin.1
      split at hd
      · right; assumption
      · left; apply BitVec.eq_of_toNat_eq; omega
    iintro %Φ ⟨#Hpkg, Hr, #Hstart, #Hend, Hpk, Hls, Htr⟩ HΦ
    wp_apply wpFxmssNodeLeaf marshaledSha256 H HP T t pkSeed pk ls sk dl st tp tr dt index
      depth hv hsk hz hLeaf $$ [Hr Hls Htr] as ⟨Hr, Hls, Htr⟩
    · iframe Hstart Hend; iframe
    iapply HΦ; iframe
  | succ n ih =>
    have hn : ¬ (st.Shape' ≠ W8 1 ∧ index.toNat = 1) := by
      intro h
      rw [ite_eq_left h] at hd
      omega
    rw [ite_eq_right hn] at hd
    have hdepth : depth.toNat < st.Depth'.toNat := by omega
    have htotal : depth + tr.depth' = st.Depth' := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]; omega
    have hz : tr.depth' ≠ W8 0 := by
      intro h; rw [h, show (W8 0 : w8).toNat = 0 from rfl] at hnum; omega
    have hb : st.Shape' = W8 1 → st.Depth'.toNat ≤ 32 := by
      intro h
      rcases hv with hu | h'
      · exact False.elim ((by decide : (W8 0 : w8) ≠ W8 1) (hu.symm.trans h))
      · exact h'.2
    have hbi : st.Shape' = W8 1 → index.toNat < 2^depth.toNat := by
      intro h
      have hh := hin.2.2.1 h
      rw [show 255 - (255-depth.toNat) = depth.toNat by omega] at hh
      exact hh
    have hui : st.Shape' ≠ W8 1 → index.toNat = 0 := by
      intro h
      have h1 := hin.2.2.2 h
      have h2 : index.toNat ≠ 1 := fun he => hn ⟨h, he⟩
      omega
    iintro %Φ ⟨#Hpkg, Hr, #Hstart, #Hend, Hpk, Hls, Htr⟩ HΦ
    wp_method_call
    wp_call
    icases (tree_fields T _ _ _).1 $$ Htr with ⟨Hk, Hd, Hz, Hl, Ha, Hb, %Hnn⟩
    wp_auto
    simp only [hz, decide_false]
    wp_auto
    by_cases hbal : st.Shape' = W8 1
    case' pos =>
      have hb1 := hk.trans hbal
      simp only [hb1, _root_.decide_true]
      wp_auto
      by_cases hsmall : uint.Z tr.depth' ≤ uint.Z (W8 10)
      · simp only [hsmall, _root_.decide_true]
        wp_auto
        rw [htotal]
        wp_apply wpFxmssSubtree H M HP PL pkSeed pk dk ls sk dl st index depth hbal hdepth.le
          (hb hbal) (hbi hbal) hsk hpk $$ [Hpk Hls]
          as %rows ⟨Hpk, Hls, %allRows, %top, Hrows, %Htop, Hroot⟩
        · iframe Hstart Hend; iframe
        ihave %Hrl := ownSlice_len _ _ _ $$ Hrows
        have hne := (List.getElem?_eq_some_iff.mp Htop).choose
        have hh : allRows.length = (sint.Z rows.len).toNat := Hrl.1
        have hb' : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z rows.len := by
          rw [show sint.Z (W64 0) = 0 from rfl]; omega
        simp only [hb', _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index (t := node.ty.SliceType) rows (sint.Z (W64 0)) _ _ top
          hb'.1 $$ [Hrows] as Hrows
        · iframe; ipureintro; exact Htop
        ihave %Htl := ownSlice_len _ _ _ $$ Hroot
        have htl : 1 = (sint.Z top.len).toNat := Htl.1
        have hb'' : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z top.len := by
          rw [show sint.Z (W64 0) = 0 from rfl]; omega
        simp only [hb'', _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index (t := node.ty) top (sint.Z (W64 0)) _ _
          (array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk index.toNat (255 - depth.toNat)
            pkSeed true st.Depth'.toNat))) hb''.1 $$ [Hroot] as Hroot
        · iframe; ipureintro; rfl
        wp_auto
        rw [decide_eq_true hbal]
        iapply HΦ; iframe
        iapply (tree_fields T tp tr dt).2
        rw [hb1]; iframe; ipureintro; exact Hnn
      simp only [hsmall, decide_false]
      wp_auto
      ihave Htr : iprop(tp ↦{dt} tr) $$ [Hk Hd Hz Hl Ha Hb]
      · iapply (tree_fields T tp tr dt).2
        rw [hb1]; iframe; ipureintro; exact Hnn
      have hs : tr.kind' = W8 1 ∨ n = 0 := .inl hb1
    case' neg =>
      have hu : st.Shape' = W8 0 := hv.resolve_right (fun h => hbal h.1)
      have hb0 := hk.trans hu
      simp only [hb0, show (W8 0 : w8) ≠ W8 1 by decide, decide_false]
      wp_auto
      by_cases hbig : uint.Z (W8 1) < uint.Z tr.depth'
      · simp only [hbig, _root_.decide_true]
        wp_auto
        have h0 : index = W64 0 := BitVec.eq_of_toNat_eq (hui hbal)
        rw [h0]
        wp_apply wpUnbalancedNodes H M HP PL pkSeed pk dk ls sk dl st tr.depth' depth hu
          (by omega) hsk hpk $$ [Hpk Hls] as %leaves %sp ⟨Hpk, Hls, %row, Hrow, %Hroot⟩
        · iframe Hstart Hend; iframe
        ihave %Hrl := ownSlice_len _ _ _ $$ Hrow
        have hne := (List.getElem?_eq_some_iff.mp Hroot).choose
        have hh : row.length = (sint.Z sp.len).toNat := Hrl.1
        have hb' : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sp.len := by
          rw [show sint.Z (W64 0) = 0 from rfl]; omega
        simp only [hb', _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index (t := node.ty) sp (sint.Z (W64 0)) _ _
          (array.mk 16 (ofU8 (BtcLean.Shrincs.fxmssNode sk 0 (255 - depth.toNat)
            pkSeed false st.Depth'.toNat))) hb'.1 $$ [Hrow] with Hrow
        · iframe; ipureintro; exact Hroot
        wp_auto
        rw [decide_eq_false hbal, show (W64 0 : w64).toNat = 0 from rfl]
        iapply HΦ; iframe
        iapply (tree_fields T tp tr dt).2
        rw [hb0]; iframe; ipureintro; exact Hnn
      simp only [hbig, decide_false]
      wp_auto
      ihave Htr : iprop(tp ↦{dt} tr) $$ [Hk Hd Hz Hl Ha Hb]
      · iapply (tree_fields T tp tr dt).2
        rw [hb0]; iframe; ipureintro; exact Hnn
      have hs : tr.kind' = W8 1 ∨ n = 0 := by
        right; change ¬ (1 : Int) < tr.depth'.toNat at hbig; omega
    all_goals
      have ht : tr.kind' = W8 0 ∨ tr.kind' = W8 1 ∧ tr.depth'.toNat ≤ 32 := by
        rw [hk]
        rcases hv with h | ⟨h,hb'⟩
        · exact .inl h
        · exact .inr ⟨h, by omega⟩
      wp_apply wpChildren T tp tr dt ht (by omega) $$ [Htr] as Htr
      · iframe
      let L := prescribedTree ⟨tr.kind', tr.depth' - W8 1⟩
      let R := if tr.kind' = W8 1 then L else zero_val Tree
      have hL : L.depth'.toNat = n := by
        change (tr.depth' - W8 1).toNat = _
        rw [BitVec.toNat_sub, show (W8 1 : w8).toNat = 1 from rfl]; omega
      have hR : R.depth'.toNat = n := by
        unfold R
        by_cases hkind : tr.kind' = W8 1
        · rw [ite_eq_left hkind]; exact hL
        · rw [ite_eq_right hkind]; exact (hs.resolve_left hkind).symm
      have hRk : R.kind' = st.Shape' := by
        unfold R
        by_cases hkind : tr.kind' = W8 1
        · rw [ite_eq_left hkind]; exact hk
        · rw [ite_eq_right hkind]; exact (ht.resolve_right (fun h => hkind h.1)).symm.trans hk
      have hd1 : (depth + W8 1).toNat = depth.toNat + 1 := by
        rw [BitVec.toNat_add, show (W8 1 : w8).toNat = 1 from rfl]; omega
      have hsize : 2 * index.toNat + 1 < 2 ^ 64 := by
        by_cases h : st.Shape' = W8 1
        · have := hb h
          have hbound : 2 ^ depth.toNat ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
          have := hbi h
          omega
        · have := hui h; omega
      have hl := shl1_u64 index (by omega)
      have hr := shl1_add1_u64 index hsize
      have hrange : ∀ j, 2 * index.toNat ≤ j → j ≤ 2 * index.toNat + 1 →
          FxmssNodeInRange st j (255 - (depth + W8 1).toNat) := by
        intro j hj hj'
        unfold FxmssNodeInRange
        rw [hd1, show 255 - (255 - (depth.toNat + 1)) = depth.toNat + 1 by omega, pow_succ]
        exact ⟨by omega, by omega, fun h => by have := hbi h; omega,
           fun h => by have := hui h; omega⟩
      wp_apply ih l_ptr L (DFrac.own 1) (index <<< W64 1) (depth + W8 1)
        (by rw [hl]; exact hrange _ (by omega) (by omega)) hk
        (by rw [hl, hd1, hL]; split <;> omega) hL $$ [Hr Hpk Hls l] as ⟨Hr, Hpk, Hls, -⟩
      · iframe Hstart Hend; iframe
      wp_apply ih r_ptr R (DFrac.own 1) (index <<< W64 1 + W64 1) (depth + W8 1)
        (by rw [hr]; exact hrange _ (by omega) (by omega)) hRk
        (by rw [hr, hd1, hR]; split
            · have : tr.kind' ≠ W8 1 := by rw [hk]; tauto
              exact hs.resolve_left this
            · omega) hR $$ [Hr Hpk Hls r] as ⟨Hr, Hpk, Hls, -⟩
      · iframe Hstart Hend; iframe
      wp_apply wpFxmssTreeAddr K (W8 255 - depth) index
      wp_apply wpH2Rep marshaledSha256 H t pkSeed adrs_ptr _ (DFrac.own 1) left_ptr right_ptr
        _ _ (DFrac.own 1) (DFrac.own 1) (BtcLean.Shrincs.fxmssNode_length ..)
        (BtcLean.Shrincs.fxmssNode_length ..) $$ [Hr adrs left right] as ⟨Hr, -, -, -⟩
      · iframe
      have hnode : decide (st.Shape' = W8 1) = true ∨ index.toNat ≠ 1 := by
        by_cases h : st.Shape' = W8 1
        · exact .inl (decide_eq_true h)
        · exact .inr (by have := hui h; omega)
      have hheight : (W8 255 - depth).toNat = 255 - depth.toNat := by
        rw [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl]; omega
      rw [hl, hr, hd1, hheight, fxmss_parent sk pkSeed _ _ _ _ hnode hdepth hD]
      iapply HΦ; iframe

end
end ShrincsGo
end Perennial
