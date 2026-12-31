import Shrincs.WorkerShares
import Shrincs.NewHasher
import Shrincs.WotsKeygen
import Shrincs.FxmssFold
import Shrincs.FxmssTreeFacts

/-!
  # Computing a balanced FXMSS subtree

  Row j has twice as many nodes as row j minus one. Each worker uses
  the global index of its leaf, which includes the index of the subtree
  root shifted by the subtree depth. After each fold the loop retains
  the row it will need for the next call.

  Checked claims:
  * `wpFxmssSubtreeRows` retains every computed row for subsequent cache reads.
  * `wpFxmssSubtree` identifies the first row with the spec's subtree root.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- A left shift whose mathematical result fits in 64 bits multiplies by a power of two. -/
theorem shift_toNat (x : w64) (k : w64) (n : Nat) (hk : k.toNat = n)
    (h : x.toNat * 2 ^ n < 2 ^ 64) : (x <<< k).toNat = x.toNat * 2 ^ n := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hk, Nat.mod_eq_of_lt h]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Each row strictly below the current row retains the nodes computed for it. -/
noncomputable def rowsBelow (rl : List GoSlice) (start stop : Nat) (R : Nat → Nat → List UInt8) :
    IProp GF :=
  iprop(□ ∀ (j : Nat) (_ : start < j ∧ j ≤ stop), ∃ (r : GoSlice),
    ⌜rl[j]? = some r⌝ ∗ r ↦*□ nodeRow (2 ^ j) (R j))

set_option maxHeartbeats 2000000 in
-- The proof executes both the worker closure and the descending reduction loop.
/-- Given a balanced tree and a subtree rooted at `(index, depth)`, Go
computes all rows, with the subtree root in the first row. -/
theorem wpFxmssSubtreeRows (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (pkSeed : List UInt8) (pk : Loc) (dk : DFrac) (ls : Loc) (sk : List UInt8)
    (dl : DFrac) (st : Structure) (index : w64) (depth : w8)
    (hs : st.Shape' = W8 1) (hd : depth.toNat ≤ st.Depth'.toNat) (hD : st.Depth'.toNat ≤ 32)
    (hi : index.toNat < 2 ^ depth.toNat) (hsk : sk.length = 16) (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st : IProp GF) }}
      (App (App (App (App (App (Val (@! fxmssSubtree)) (Val #pk)) (Val #ls))
        (Val #index)) (Val #depth)) (Val #st.Depth'))
    {{ (rows : GoSlice), RET #rows;
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        ∃ (allRows : List GoSlice) (top : GoSlice), rows ↦* allRows ∗
          ⌜allRows[0]? = some top⌝ ∗ top ↦* [array.mk 16 (ofU8
            (BtcLean.Shrincs.fxmssNode sk index.toNat (255 - depth.toNat) pkSeed true
              st.Depth'.toNat))] ∗
          rowsBelow allRows 0 (st.Depth'.toNat - depth.toNat)
            (fun j i => BtcLean.Shrincs.fxmssNode sk (index.toNat * 2 ^ j + i)
              (255 - (depth.toNat + j)) pkSeed true st.Depth'.toNat) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type
  have := K.shape_type; have := K.structure_type; have := K.leafSecret_type
  have := K.fxmssSubtree_unfold
  set d := depth.toNat with hdep
  set p := st.Depth'.toNat - d with hp
  have hdp : d + p = st.Depth'.toNat := by omega
  let R := fun j i => BtcLean.Shrincs.fxmssNode sk (index.toNat * 2 ^ j + i)
    (255 - (d + j)) pkSeed true st.Depth'.toNat
  have hbound : ∀ j ≤ p, index.toNat * 2 ^ j + 2 ^ j ≤ 2 ^ 32 := by
    intro j hj
    rw [← Nat.succ_mul]
    apply (Nat.mul_le_mul_right _ hi).trans
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  set l := st.Depth' - depth with hl
  have hlp : l.toNat = p := by rw [hl, BitVec.toNat_sub]; omega
  have hlen : sint.Z (W64 (uint.Z (l + W8 1))) = ↑(p + 1) := by
    have : (l + W8 1).toNat = p + 1 := by
      rw [BitVec.toNat_add, show (W8 1 : w8).toNat = 1 by rfl]; omega
    simp only [uint.Z, this]
    exact sint_W64_nat _ (by omega)
  iintro %Φ ⟨#Hpkg, #Hstart, #Hend, Hpk, Hls⟩ HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_slice_make2 (V := GoSlice) (st := node.ty.SliceType.SliceType)
    (t := node.ty.SliceType) _ $$ [] as %rows ⟨Hrows, Hcap⟩
  · ipureintro; rw [← hl, hlen]; omega
  rw [← hl]
  iapply wp_fupd
  ipersist ls
  ipersist first
  ipersist leafHeight
  have hn : (W64 (uint.Z l)).toNat = p := by word
  have hcnt : sint.Z (W64 1 <<< W64 (uint.Z l)) = ↑(2 ^ p : Nat) := by
    have hb : 2 ^ p ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul := shift_toNat (W64 1) _ _ hn (by rw [show (W64 1 : w64).toNat = 1 from rfl]; omega)
    rw [show (W64 1 : w64).toNat = 1 from rfl, Nat.one_mul] at hmul
    word
  let F := fun q : DFrac => (ls ↦{q} leafSecret.mk (array.mk 16 (ofU8 sk)) st : IProp GF)
  obtain ⟨q, eq⟩ := splitWorkers F (2 ^ p) (Nat.two_pow_pos p) dl
  ihave Hls := eq.1 $$ Hls
  wp_apply PL pk pkSeed dk _ (2 ^ p) _ (fun i => F (q i)) (fun i => F (q i)) (R p) hcnt hpk
    (Nat.pow_le_pow_right (by omega) (by omega))
    $$ [Hpk Hls] as %leaves ⟨Hpk, Hls, Hleaves⟩
  · iframe
    imodintro
    iintro %t %k %hk %Ψ Hr Hls HΨ
    wp_auto
    wp_apply wpWotsCPubKey marshaledSha256 H HP t pkSeed ls sk (q (sint.Z k).toNat)
      _ _ st hsk (.inr hs) $$ [Hr Hls] as ⟨Hr, Hls⟩
    · unfold F; iframe Hstart Hend; iframe
    have hi0 : (index <<< W64 (uint.Z l) + k).toNat =
        index.toNat * 2 ^ p + (sint.Z k).toNat := by
      have hb := hbound p le_rfl
      have he : k.toNat = (sint.Z k).toNat := by word
      rw [BitVec.toNat_add, shift_toNat _ _ _ hn (by omega), he]; omega
    have hh : (W8 255 - st.Depth').toNat = 255 - (d + p) := by
      rw [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl]; omega
    unfold F R
    rw [hi0, hh, decide_eq_true hs, fxmss_leaf _ _ _ _ _ _ (.inl hdp) (by omega)]
    iapply HΨ $$ Hr Hls
  ihave Hls := eq.2 $$ Hls
  rw [show sint.nat (W64 (uint.Z (l + W8 1))) = p + 1 by simp only [sint.nat, hlen]; omega]
  ihave %Hrl := ownSlice_len _ _ _ $$ Hrows
  have hrl : sint.Z rows.len = p + 1 := by
    have h1 : (List.replicate (p + 1) (zero_val GoSlice)).length = (sint.Z rows.len).toNat := Hrl.1
    rw [List.length_replicate] at h1
    omega
  have hli : sint.Z (W64 (uint.Z l)) = p := by word
  have hb : 0 ≤ sint.Z (W64 (uint.Z l)) ∧ sint.Z (W64 (uint.Z l)) < sint.Z rows.len := by omega
  simp only [hb, _root_.and_self, ↓reduceIte]
  rw [hli]
  wp_apply wp_store_slice_index (t := node.ty.SliceType) rows (p : Int) _ _ $$ [Hrows] with Hrows
  · iframe; ipureintro; simp
  wp_auto
  wp_apply wpNewHasher K H.sha H.generic M pk pkSeed dk $$ [Hpk] as %t ⟨Hpk, Hr⟩
  · iframe
  ihave IH : iprop(∃ (k : w64) (rl : List GoSlice) (row : GoSlice),
      "k" ∷ k_ptr ↦ k ∗ "Hrows" ∷ rows ↦* rl ∗ "Hr" ∷ hasherRep marshaledSha256 t pkSeed ∗
      "Hrow" ∷ row ↦* nodeRow (2 ^ (sint.Z k + 1).toNat) (R (sint.Z k + 1).toNat) ∗
      "Htail" ∷ rowsBelow rl (sint.Z k + 1).toNat p R ∗
      "%Hk" ∷ ⌜-1 ≤ sint.Z k ∧ sint.Z k < p ∧ rl.length = p + 1 ∧
        rl[(sint.Z k + 1).toNat]? = some row⌝)
      $$ [k Hrows Hr Hleaves]
  · iexists (W64 (uint.Z l) - W64 1),
      ((List.replicate (p + 1) (zero_val GoSlice)).set (p : Int).toNat leaves), leaves
    have hkm : sint.Z (W64 (uint.Z l) - W64 1) = p - 1 := by word
    rw [hkm, Int.sub_add_cancel, Int.toNat_natCast]
    iframe
    isplitr
    · unfold rowsBelow
      imodintro
      iintro %j %hj
      omega
    ipureintro
    simp
  wp_for IH
  by_cases hk : sint.Z (W64 0) ≤ sint.Z k
  · simp only [hk, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hk : 0 ≤ sint.Z k := hk
    set a := (sint.Z k).toNat with ha
    have hap : a < p := by omega
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    have hbs : 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) < sint.Z rows.len := by omega
    simp only [hbs, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index (t := node.ty.SliceType) rows (sint.Z (k + W64 1)) _ _
      row hbs.1 $$ [Hrows] with Hrows
    · iframe; ipureintro; rw [hk1]; exact Hk.2.2.2
    unfold go.shiftCount
    wp_auto
    simp only [show ¬ sint.Z k < sint.Z (W64 0) by word, decide_false]
    wp_auto
    have hb := hbound a (by omega)
    have hfirst : (index <<< k).toNat = index.toNat * 2 ^ a :=
      shift_toNat _ _ _ (by word) (lt_of_le_of_lt ((Nat.le_add_right _ _).trans hb) (by decide))
    have hdepth : (depth + W8 (sint.Z k)).toNat = d + a := by
      rw [BitVec.toNat_add]; simp only [W8, BitVec.toNat_ofInt]; omega
    have hP : ∀ i < 2 ^ a, R a i = BtcLean.Shrincs.hashH pkSeed
        (.fxmssTree (255 - (depth + W8 (sint.Z k)).toNat) ((index <<< k).toNat + i))
        (R (a + 1) (2 * i) ++ R (a + 1) (2 * i + 1)) := by
      intro i _
      unfold R
      rw [hfirst, hdepth, fxmss_parent _ _ _ _ _ _ (.inl rfl) (by omega) (by omega), pow_succ,
        ← Nat.add_assoc,
        show 2 * (index.toNat * 2 ^ a + i) = index.toNat * (2 ^ a * 2) + 2 * i by ring]
      simp only [Nat.add_assoc]
    rw [show (sint.Z k + 1).toNat = a + 1 by omega, pow_succ, Nat.mul_comm (2 ^ a) 2]
    wp_apply wpFxmssFold marshaledSha256 H t pkSeed row (index <<< k) (depth + W8 (sint.Z k))
      (2 ^ a) (by rw [hfirst]; exact hb) (R (a + 1)) (R a)
      (fun _ => BtcLean.Shrincs.fxmssNode_length ..) hP
      $$ [Hr Hrow] as %next ⟨Hr, Hprev, Hnext⟩
    · iframe
    imod ownSlice_persist $$ Hprev with #Hprev
    have hbk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z rows.len := by omega
    simp only [hbk, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index (t := node.ty.SliceType) rows (sint.Z k) _ _ $$ [Hrows] with Hrows
    · iframe; ipureintro; omega
    wp_for_post
    iframe
    iexists (k - W64 1), (rl.set (sint.Z k).toNat next), next
    have hkm : sint.Z (k - W64 1) = sint.Z k - 1 := by word
    rw [hkm, Int.sub_add_cancel, ← ha]
    iframe
    isplitl [Htail]
    · unfold rowsBelow
      icases Htail with #Htail
      imodintro
      iintro %j %hj
      rw [List.getElem?_set_ne (by omega)]
      by_cases he : j = a + 1
      · subst j
        rw [pow_succ, Nat.mul_comm (2 ^ a) 2]
        iexists row
        iframe Hprev
        ipureintro
        rw [show a + 1 = (sint.Z k + 1).toNat by omega]
        exact Hk.2.2.2
      · iapply Htail $$ %j %(by omega)
    ipureintro
    rw [List.length_set, List.getElem?_set_self (by omega)]
    exact ⟨by omega, by omega, by omega, rfl⟩
  have hend : sint.Z k = -1 := by
    have : ¬ 0 ≤ sint.Z k := hk
    omega
  simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  imodintro
  unfold F
  iapply HΦ
  iframe Hpk Hls
  iexists rl, row
  rw [hend, show ((-1 : Int) + 1).toNat = 0 from rfl]
  have he := Hk.2.2.2
  rw [hend, show ((-1 : Int) + 1).toNat = 0 from rfl] at he
  simp only [nodeRow, R, pow_zero, List.range_one, List.map_cons, List.map_nil,
    Nat.mul_one, Nat.add_zero]
  iframe; ipureintro; exact he

/-- Given a balanced tree and a subtree rooted at `(index, depth)`, Go
computes a single top node equal to the root of that subtree. -/
theorem wpFxmssSubtree (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (pkSeed : List UInt8) (pk : Loc) (dk : DFrac) (ls : Loc) (sk : List UInt8)
    (dl : DFrac) (st : Structure) (index : w64) (depth : w8)
    (hs : st.Shape' = W8 1) (hd : depth.toNat ≤ st.Depth'.toNat) (hD : st.Depth'.toNat ≤ 32)
    (hi : index.toNat < 2 ^ depth.toNat) (hsk : sk.length = 16) (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st : IProp GF) }}
      (App (App (App (App (App (Val (@! fxmssSubtree)) (Val #pk)) (Val #ls))
        (Val #index)) (Val #depth)) (Val #st.Depth'))
    {{ (rows : GoSlice), RET #rows;
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        ∃ (allRows : List GoSlice) (top : GoSlice), rows ↦* allRows ∗
          ⌜allRows[0]? = some top⌝ ∗ top ↦* [array.mk 16 (ofU8
            (BtcLean.Shrincs.fxmssNode sk index.toNat (255 - depth.toNat) pkSeed true
              st.Depth'.toNat))] }} := by
  iintro %Φ ⟨#Hpkg, #Hstart, #Hend, Hpk, Hls⟩ HΦ
  wp_apply wpFxmssSubtreeRows H M HP PL pkSeed pk dk ls sk dl st index depth hs hd hD hi hsk hpk
    $$ [Hpk Hls] as %rows ⟨Hpk, Hls, %rl, %top, Hrows, %Htop, Hroot, -⟩
  · iframe Hstart Hend; iframe
  iapply HΦ
  iframe Hpk Hls
  iexists rl, top
  iframe; ipureintro; exact Htop

end
end ShrincsGo
end Perennial
