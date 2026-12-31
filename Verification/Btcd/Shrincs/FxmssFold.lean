import Shrincs.NodeRow
import Shrincs.Chains
import Shrincs.HasherRep
import Shrincs.SliceFacts

/-!
  # Hashing a balanced FXMSS row

  Every parent consumes two consecutive children from a read-only row.
  Splitting the row into fractional permissions lets the two arguments
  to `h2` borrow the same backing array independently.

  Checked claims:
  * `wpFxmssFold` computes one parent per pair and preserves the child row.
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


-- The range loop allocates one index for the loop and another for the body.
-- The Iris renaming tactic distinguishes them but leaves the Lean goal unchanged.
set_option linter.unusedTactic false in
set_option maxHeartbeats 800000 in
-- The range body performs two borrows and a write through dynamic slice indices.
/-- Folding a row of twice `m` children returns the `m` parent hashes in
order. The first parent has the given index at the given tree depth. -/
theorem wpFxmssFold (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (children : GoSlice) (first : w64) (depth : w8)
    (m : Nat) (hm : first.toNat + m ≤ 2 ^ 32)
    (C P : Nat → List UInt8) (hC : ∀ i, (C i).length = 16)
    (hP : ∀ i < m, P i = BtcLean.Shrincs.hashH pkSeed
      (.fxmssTree (255 - depth.toNat) (first.toNat + i)) (C (2 * i) ++ C (2 * i + 1))) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ children ↦* nodeRow (2 * m) C : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"fxmssFold"))
        (Val #children)) (Val #first)) (Val #depth))
    {{ (parents : GoSlice), RET #parents; hasherRep marshaled t pkSeed ∗
        children ↦* nodeRow (2 * m) C ∗ parents ↦* nodeRow m P }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr, Hchildren⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  ihave %HL := ownSlice_len _ _ _ $$ Hchildren
  have hlen : sint.Z children.len = 2 * (m : Int) := by
    have h0 : (nodeRow (2 * m) C).length = (sint.Z children.len).toNat := HL.1
    simp only [nodeRow, List.length_map, List.length_range] at h0
    have := HL.2
    omega
  have hdiv : sint.Z (BitVec.sdiv children.len (W64 2)) = (m : Int) := by word
  wp_apply wp_slice_make2 (V := node) (st := node.ty.SliceType) (t := node.ty) _
    $$ [] as %ps ⟨Hps, Hcap⟩
  · ipureintro; omega
  rw [show sint.nat (BitVec.sdiv children.len (W64 2)) = m by simp only [sint.nat, hdiv]; omega]
  ihave %Hpl := ownSlice_len _ _ _ $$ Hps
  have hplen : sint.Z ps.len = (m : Int) := by
    have h0 : (List.replicate m (zero_val node)).length = (sint.Z ps.len).toNat := Hpl.1
    rw [List.length_replicate] at h0
    have := Hpl.2
    omega
  rename_i ikey_ptr
  irename : (ikey_ptr ↦ zero_val w64 : IProp GF) => ikey
  let row := fun k => nodeRow k P ++ List.replicate (m - k) (zero_val node)
  have rowlen : ∀ k ≤ m, (row k).length = m := by
    intro k hk
    simp [row, nodeRow]; omega
  ihave IH : iprop(∃ (k kk : w64),
      "i" ∷ i_ptr ↦ k ∗ "ikey" ∷ ikey_ptr ↦ kk ∗
      "Hps" ∷ ps ↦* row (sint.Z k).toNat ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "Hchildren" ∷ children ↦* nodeRow (2 * m) C ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ m⌝) $$ [i ikey Hps Hr Hchildren]
  · iexists _, _
    iframe
    simp only [row, show sint.Z (W64 0) = 0 from rfl, Int.toNat_zero, nodeRow,
      List.range_zero, List.map_nil, Nat.sub_zero, List.nil_append]
    iframe
    ipureintro; omega
  wp_for IH
  wp_if_destruct
  · have hk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z ps.len := ⟨Hk.1, Hif⟩
    set a := (sint.Z k).toNat with ha
    have ham : a < m := by omega
    have hlookup : (row a)[a]? = some (zero_val node) := by
      simp [row, nodeRow, show 0 < m - a by omega]
    simp only [hk, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index (t := node.ty) ps (sint.Z k) _ _ (zero_val node) Hk.1
      $$ [Hps] with Hps
    · iframe; ipureintro; exact hlookup
    wp_apply wpFxmssTreeAddr K (W8 255 - depth) _
    have hL : sint.Z (W64 2 * k) = 2 * (a : Int) := by word
    have hR : sint.Z (W64 2 * k + W64 1) = 2 * (a : Int) + 1 := by word
    have hbL : 0 ≤ sint.Z (W64 2 * k) ∧ sint.Z (W64 2 * k) < sint.Z children.len := by omega
    have hbR : 0 ≤ sint.Z (W64 2 * k + W64 1) ∧
        sint.Z (W64 2 * k + W64 1) < sint.Z children.len := by omega
    simp only [hbL, _root_.and_self, ↓reduceIte]
    wp_auto
    simp only [hbR, _root_.and_self, ↓reduceIte]
    wp_auto
    have halves := (ownSlice_fractional (GF := GF) children (nodeRow (2 * m) C)).fractional
      (1 : Qp).half (1 : Qp).half
    rw [Qp.half_add_half] at halves
    icases halves.1 $$ Hchildren with ⟨CL, CR⟩
    let dq := DFrac.own (1 : Qp).half
    have hl : (sint.Z (W64 2 * k)).toNat = 2 * a := by omega
    have hr : (sint.Z (W64 2 * k + W64 1)).toNat = 2 * a + 1 := by omega
    have hle : (nodeRow (2 * m) C)[(sint.Z (W64 2 * k)).toNat]? =
        some (array.mk 16 (ofU8 (C (2 * a)))) := by rw [hl]; exact nodeRowLookup _ _ _ (by omega)
    have hre : (nodeRow (2 * m) C)[(sint.Z (W64 2 * k + W64 1)).toNat]? =
        some (array.mk 16 (ofU8 (C (2 * a + 1)))) := by
          rw [hr]; exact nodeRowLookup _ _ _ (by omega)
    icases ownSlice_elem_acc _ _ children dq _ hbL.1 hle $$ CL with ⟨L, CL⟩
    icases ownSlice_elem_acc _ _ children dq _ hbR.1 hre $$ CR with ⟨Rt, CR⟩
    wp_apply wpH2Rep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) _ _ (C (2 * a))
      (C (2 * a + 1)) dq dq (hC _) (hC _) $$ [Hr adrs L Rt] as ⟨Hr, Ha, L, Rt⟩
    · iframe
    ihave CL := CL $$ %_ L
    ihave CR := CR $$ %_ Rt
    rw [set_of_lookup hle, set_of_lookup hre]
    ihave Hchildren := halves.2 $$ [CL CR]
    · iframe
    have hgt : (W8 255 - depth).toNat = 255 - depth.toNat := by
      rw [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl]
      have := depth.isLt
      omega
    have hidx : (first + k).toNat = first.toNat + a := by
      have hk' : k.toNat = a := by word
      rw [BitVec.toNat_add, hk']; omega
    rw [hgt, hidx, ← hP _ ham]
    simp only [hk, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index (t := node.ty) ps (sint.Z k) _ _ $$ [Hps] with Hps
    · iframe; ipureintro; rw [rowlen _ (by omega)]; omega
    have hstep : (row a).set (sint.Z k).toNat (array.mk 16 (ofU8 (P a))) = row (a + 1) := by
      have hrow : (nodeRow a P).length = a := by simp [nodeRow]
      unfold row
      rw [← ha, List.set_append_right _ _ (by omega), hrow, Nat.sub_self,
        show m - a = m - (a + 1) + 1 by omega, List.replicate_succ, List.set_cons_zero]
      simp only [nodeRow, List.range_succ, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
    rw [hstep]
    wp_auto
    wp_for_post
    iframe
    iexists (k + W64 1), k
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    rw [show (sint.Z (k + W64 1)).toNat = a + 1 by omega]
    iframe
    ipureintro; omega
  have hk : (sint.Z k).toNat = m := by omega
  rw [hk, show row m = nodeRow m P by simp [row]]
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
