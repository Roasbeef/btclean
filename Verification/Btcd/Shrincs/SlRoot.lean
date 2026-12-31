import Shrincs.NodeRow
import Shrincs.NewHasher
import Shrincs.Address
import Shrincs.SliceFacts

/-!
  # The top XMSS root

  Go clones the 512 top-layer leaves and overwrites the clone one row at
  a time. After writing the first `i` parents the nodes at `2*i` and `2*i+1`
  still hold children. This also handles the first iteration, which reads
  both children before replacing child zero with parent zero.

  Checked claims:
  - `wpSlRoot` returns the top XMSS root and preserves the caller's leaf slice.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo
variable [GooseExts]

private def topNode (sk pkSeed : List UInt8) (h i : Nat) : List UInt8 :=
  BtcLean.Shrincs.xmssNode sk i h pkSeed 4 0

/-- The 512 leaves of the layer-four XMSS tree are the WOTS-TW public keys in order. -/
def topLeaves (sk pkSeed : List UInt8) : List node :=
  nodeRow 512 (fun i => BtcLean.Shrincs.xmssNode sk i 0 pkSeed 4 0)

private def mixedRow (m : Nat) (C P : Nat → List UInt8) (a : Nat) : List node :=
  nodeRow a P ++ (nodeRow (2 * m) C).drop a

private theorem mixedLookup (m : Nat) (C P : Nat → List UInt8) (a i : Nat)
    (ha : a ≤ i) (hi : i < 2 * m) :
    (mixedRow m C P a)[i]? = some (array.mk 16 (ofU8 (C i))) := by
  have hl : (nodeRow a P).length = a := by simp [nodeRow]
  rw [mixedRow, List.getElem?_append_right (by omega), List.getElem?_drop, hl,
    Nat.add_sub_of_le ha, nodeRowLookup _ _ _ hi]

private theorem mixedStep (m : Nat) (C P : Nat → List UInt8) (a : Nat) (ha : a < m) :
    (mixedRow m C P a).set a (array.mk 16 (ofU8 (P a))) = mixedRow m C P (a + 1) := by
  have hl : (nodeRow a P).length = a := by simp [nodeRow]
  have hi : a < (nodeRow (2 * m) C).length := by simp [nodeRow]; omega
  rw [mixedRow, List.set_append_right _ _ (by omega), hl, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero, mixedRow]
  simp only [nodeRow, List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
    List.singleton_append]

section
variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

private theorem wpCloneNodes (K : ShrincsCode)
    (HC : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty))
    (s : GoSlice) (dq : DFrac) (xs : List node) (hx : xs ≠ []) :
    {{ (s ↦*{dq} xs : IProp GF) }}
      (App (Val #(functions slices.Clone [node.ty.SliceType, node.ty])) (Val #s))
    {{ (copy : GoSlice), RET #copy; s ↦*{dq} xs ∗ copy ↦* xs }} := by
  have := K.node_type
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hnn : s ≠ slice.nil := by
    intro he
    apply hx
    apply List.eq_nil_of_length_eq_zero
    rw [Hlen.1, he]; rfl
  simp only [decide_eq_false hnn]
  wp_pure; wp_pure; wp_pure; wp_pure; wp_pure; wp_pure
  wp_bind (App (Val (GoInstruction (CompositeLiteral node.ty.SliceType))) (Val (LiteralValueV _)))
  iapply wp_slice_literal_nonnull (V := node) (t := node.ty) []
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %sl_ptr %Hnn ⟨Hsl, Hcap⟩
  wp_auto
  wp_apply wp_slice_append (V := node) (t := node.ty) _ [] s xs dq $$ [Hsl Hcap Hs]
    with %s' ⟨Hs', -, Hs⟩
  · iframe
  rw [List.nil_append]
  iapply HΦ
  iframe

-- The linter cannot see that `irename` names the inaccessible range counter in Iris.
set_option linter.unusedTactic false in
set_option maxHeartbeats 2000000 in
-- The body contains the outer height loop and the nested in-place fold.
/-- For a slice holding the 512 top-layer XMSS leaves, `slRoot` returns the
root at height nine and preserves the original slice and public seed. -/
theorem wpSlRoot (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HC : FuncUnfold slices.Clone [node.ty.SliceType, node.ty]
      (slices.Clone.impl node.ty.SliceType node.ty))
    (pk : Loc) (pkSeed sk : List UInt8) (dpk : DFrac) (leaves : GoSlice) (dl : DFrac) :
    {{ (sha256Pkg ∗ pk ↦{dpk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        leaves ↦*{dl} topLeaves sk pkSeed : IProp GF) }}
      (App (App (Val (@! slRoot)) (Val #pk)) (Val #leaves))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.xmssNode sk 0 9 pkSeed 4 0)) : GoArray w8 16);
        pk ↦{dpk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        leaves ↦*{dl} topLeaves sk pkSeed }} := by
  have K := H.code
  have := K.node_type; have := K.hasher_type; have := K.address_type; have := K.slRoot_unfold
  iintro %Φ ⟨#Hpkg, Hpk, Hleaves⟩ HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply wpCloneNodes K HC leaves dl (topLeaves sk pkSeed) (by
    intro he
    have := congrArg List.length he
    simp [topLeaves, nodeRow] at this) $$ [Hleaves] as %r ⟨Hleaves, Hr⟩
  · iframe
  wp_apply wpNewHasher K H.sha H.generic M pk pkSeed dpk $$ [Hpk] as %t ⟨Hpk, Ht⟩
  · iframe
  ihave IH : iprop(∃ (h : Nat) (row : GoSlice),
      "height" ∷ height_ptr ↦ W32 ((h + 1 : Nat) : Int) ∗ "row" ∷ row_ptr ↦ row ∗
      "Hr" ∷ row ↦* nodeRow (2 ^ (9 - h)) (topNode sk pkSeed h) ∗
      "Ht" ∷ hasherRep marshaledSha256 t pkSeed ∗ "%Hh" ∷ ⌜h ≤ 9⌝) $$ [height row Hr Ht]
  · iexists 0, r
    iframe
    ipureintro; omega
  wp_for IH
  have hheight : (W32 ((h + 1 : Nat) : Int)).toNat = h + 1 := by
    simp only [W32, BitVec.toNat_ofInt]; omega
  have hz : uint.Z (W32 ((h + 1 : Nat) : Int)) = ((h + 1 : Nat) : Int) := by
    simp only [uint.Z, hheight]
  have hz9 : uint.Z (W32 9) = 9 := rfl
  wp_if_destruct
  · have h9 : h < 9 := by omega
    set m := 2 ^ (9 - (h + 1)) with hm
    have hm9 : m ≤ 512 := Nat.pow_le_pow_right (by decide) (by omega : 9 - (h + 1) ≤ 9)
    have h2m : 2 ^ (9 - h) = 2 * m := by
      rw [show 9 - h = 9 - (h + 1) + 1 by omega, pow_succ', hm]
    rw [h2m]
    set C := topNode sk pkSeed h with hC
    set P := topNode sk pkSeed (h + 1) with hP
    ihave %HL := ownSlice_len _ _ _ $$ Hr
    ihave %HW := ownSlice_wf _ _ _ $$ Hr
    have hlen : sint.Z row.len = 2 * (m : Int) := by
      have h0 : (nodeRow (2*m) C).length = (sint.Z row.len).toNat := HL.1
      simp only [nodeRow, List.length_map, List.length_range] at h0
      have := HL.2
      omega
    set half := BitVec.sdiv row.len (W64 2) with hhalf
    have hdiv : sint.Z half = (m : Int) := by rw [hhalf]; word
    have h0 : sint.Z (W64 0) = 0 := rfl
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z half ∧
        sint.Z half ≤ sint.Z row.cap := by omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_auto
    rename_i ikey_ptr
    irename : (ikey_ptr ↦ zero_val w64 : IProp GF) => ikey
    set ps := slice.slice row (GoArray w8 16) (W64 0) half with hps
    have hplen : sint.Z ps.len = (m : Int) := by
      simp only [hps, slice.slice]; word
    have href (i : Int) : sliceIndexRef node i ps = sliceIndexRef node i row := by
      simp only [sliceIndexRef, hps, slice.slice, h0, go.arrayIndexRef_0]
    ihave JH : iprop(∃ (k kk : w64),
        "i" ∷ i_ptr ↦ k ∗ "ikey" ∷ ikey_ptr ↦ kk ∗
        "Hr" ∷ row ↦* mixedRow m C P (sint.Z k).toNat ∗
        "Ht" ∷ hasherRep marshaledSha256 t pkSeed ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ m⌝) $$ [i ikey Hr Ht]
    · iexists _, _
      iframe
      rw [h0, Int.toNat_zero, show mixedRow m C P 0 = nodeRow (2 * m) C by
        simp [mixedRow, nodeRow]]
      iframe
      ipureintro; omega
    wp_for JH
    by_cases hlt : sint.Z k < sint.Z ps.len
    · have hk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z ps.len := ⟨Hk.1, hlt⟩
      set a := (sint.Z k).toNat with ha
      have ham : a < m := by omega
      simp only [hlt, _root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [hk, _root_.and_self, ↓reduceIte]
      rw [href]
      wp_apply wp_load_slice_index (t := node.ty) row (sint.Z k) _ _
        (array.mk 16 (ofU8 (C a))) Hk.1 $$ [Hr] with Hr
      · iframe; ipureintro; exact mixedLookup m C P a a le_rfl (by omega)
      wp_apply wpXmssTreeAddr K (W8 4) (W64 0) (W32 ((h + 1 : Nat) : Int)) (W32 (sint.Z k))
      have hL : sint.Z (W64 2 * k) = 2 * (a : Int) := by word
      have hR : sint.Z (W64 2 * k + W64 1) = 2 * (a : Int) + 1 := by word
      have hbL : 0 ≤ sint.Z (W64 2 * k) ∧ sint.Z (W64 2 * k) < sint.Z row.len := by omega
      have hbR : 0 ≤ sint.Z (W64 2 * k + W64 1) ∧
          sint.Z (W64 2 * k + W64 1) < sint.Z row.len := by omega
      simp only [hbL, _root_.and_self, ↓reduceIte]
      wp_auto
      simp only [hbR, _root_.and_self, ↓reduceIte]
      wp_auto
      have halves := (ownSlice_fractional (GF := GF) row (mixedRow m C P a)).fractional
        (1 : Qp).half (1 : Qp).half
      rw [Qp.half_add_half] at halves
      icases halves.1 $$ Hr with ⟨CL, CR⟩
      let dq := DFrac.own (1 : Qp).half
      have hle : (mixedRow m C P a)[(sint.Z (W64 2 * k)).toNat]? =
          some (array.mk 16 (ofU8 (C (2*a)))) := by
        rw [show (sint.Z (W64 2 * k)).toNat = 2 * a by omega]
        exact mixedLookup _ _ _ _ _ (by omega) (by omega)
      have hre : (mixedRow m C P a)[(sint.Z (W64 2 * k + W64 1)).toNat]? =
          some (array.mk 16 (ofU8 (C (2*a+1)))) := by
        rw [show (sint.Z (W64 2 * k + W64 1)).toNat = 2 * a + 1 by omega]
        exact mixedLookup _ _ _ _ _ (by omega) (by omega)
      icases ownSlice_elem_acc _ _ row dq _ hbL.1 hle $$ CL with ⟨L, CL⟩
      icases ownSlice_elem_acc _ _ row dq _ hbR.1 hre $$ CR with ⟨Rt, CR⟩
      have hClen : ∀ i, (C i).length = 16 := fun _ => BtcLean.Shrincs.xmssNode_length ..
      wp_apply wpH2Rep marshaledSha256 H t pkSeed adrs_ptr _ (DFrac.own 1) _ _ (C (2*a))
        (C (2*a+1)) dq dq (hClen _) (hClen _) $$ [Ht adrs L Rt] as ⟨Ht, -, L, Rt⟩
      · iframe
      ihave CL := CL $$ %_ L
      ihave CR := CR $$ %_ Rt
      rw [list_set_lookup_self _ _ _ hle, list_set_lookup_self _ _ _ hre]
      ihave Hr := halves.2 $$ [CL CR]
      · iframe
      have ha32 : (W32 (sint.Z k)).toNat = a := by simp only [W32, BitVec.toNat_ofInt]; omega
      have hparent : P a = BtcLean.Shrincs.hashH pkSeed (.xmssTree 4 0 (h+1) a)
          (C (2*a) ++ C (2*a+1)) := by
        simp only [hP, hC, topNode, BtcLean.Shrincs.xmssNode, Nat.shiftLeft_eq, pow_one,
          Nat.mul_comm]
      simp only [hk, _root_.and_self, ↓reduceIte]
      rw [href, hheight, ha32, ← hparent]
      wp_auto
      wp_apply wp_store_slice_index (t := node.ty) row (sint.Z k) (mixedRow m C P a) _
        $$ [Hr] with Hr
      · iframe; ipureintro; simp only [mixedRow, nodeRow, List.length_append,
          List.length_map, List.length_range, List.length_drop]; omega
      rw [← ha, mixedStep _ _ _ _ ham]
      wp_for_post
      iframe
      iexists (k + W64 1), k
      rw [show sint.Z (k + W64 1) = sint.Z k + 1 by word,
        show (sint.Z k + 1).toNat = a + 1 by omega]
      iframe
      ipureintro; omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hkm : (sint.Z k).toNat = m := by omega
    rw [hkm]
    have hsplit := ownSlice_split_all (V := node) (GF := GF) half row (DFrac.own 1)
      (mixedRow m C P m) ⟨by omega, by omega⟩
    icases hsplit.1 $$ Hr with ⟨Hps, -⟩
    rw [show sint.nat half = m by simp only [sint.nat, hdiv]; omega,
      show (mixedRow m C P m).take m = nodeRow m P from List.take_left' (by simp [nodeRow])]
    wp_auto
    wp_for_post
    iframe
    iexists h + 1, ps
    rw [show W32 ((h + 1 : Nat) : Int) + W32 1 = W32 ((h + 1 + 1 : Nat) : Int) by
      apply BitVec.eq_of_toNat_eq; simp only [W32, BitVec.toNat_add, BitVec.toNat_ofInt]
      push_cast; omega]
    iframe
    ipureintro; omega
  have h9 : h = 9 := by omega
  rw [h9, show 2 ^ (9 - 9 : Nat) = 1 from rfl]
  ihave %HL := ownSlice_len _ _ _ $$ Hr
  have hlen : sint.Z row.len = 1 := by
    have h0 : (nodeRow 1 (topNode sk pkSeed 9)).length = (sint.Z row.len).toNat := HL.1
    simp only [nodeRow, List.length_map, List.length_range] at h0
    omega
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z row.len := by
    rw [hlen]; decide
  simp only [hb, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index (t := node.ty) row (sint.Z (W64 0)) _ _
    (array.mk 16 (ofU8 (BtcLean.Shrincs.xmssNode sk 0 9 pkSeed 4 0))) hb.1 $$ [Hr] as Hr
  · iframe; ipureintro; exact nodeRowLookup 1 (topNode sk pkSeed 9) 0 (by decide)
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
