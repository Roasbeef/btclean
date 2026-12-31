import Shrincs.BalancedCacheRep

/-!
  # Building the balanced FXMSS node cache

  The constructor computes one bottom subtree at a time. Its root enters
  the split row, and the signer keeps the first subtree. The remaining
  folds construct every upper row from the split row up to the root.

  Checked claims:
  * `wpNewBalancedCache` returns the cache of a prescribed balanced tree
    or the unsupported-depth error when its upper part exceeds 20 levels.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

private theorem wpMinBottom (a b : w8) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [go.uint8, go.uint8])) (Val #a)) (Val #b))
    {{ RET #(if uint.Z a < uint.Z b then a else b); True }} := by
  iintro %Φ _ HΦ
  wp_func_call
  wp_call
  by_cases h : uint.Z a < uint.Z b
  · rw [_root_.decide_eq_true h, ite_eq_left h]
    wp_auto
    iapply HΦ $$ %trivial
  rw [_root_.decide_eq_false h, ite_eq_right h]
  wp_auto
  iapply HΦ $$ %trivial

set_option maxHeartbeats 3200000 in
-- Both Go loops track the contents and ownership of the rows they retain.
/-- With the standard ten bottom levels, a prescribed balanced tree of at most
thirty levels yields its cache. A deeper tree returns the unsupported error. -/
theorem wpNewBalancedCache (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (C : CacheCode) (pkSeed : List UInt8) (pk : Loc) (dk : DFrac) (ls : Loc)
    (sk : List UInt8) (dl : DFrac) (st : Structure) (eU : GoInterface)
    (hs : st.Shape' = W8 1) (hD : st.Depth'.toNat ≤ 32)
    (hsk : sk.length = 16) (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗ globalAddr ErrNodeCacheUnsupported ↦□ eU ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st : IProp GF) }}
      (App (App (App (App (App (App (Val (@! newBalancedCache)) (Val #pk)) (Val #ls))
        (Val #(W64 0))) (Val #(W8 0))) (Val #st.Depth')) (Val #(W8 10)))
    {{ (bc : Loc), RET (PairV #bc #(if st.Depth'.toNat ≤ 30 then interface.nil else eU));
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        if st.Depth'.toNat ≤ 30 then ownBalanced st sk pkSeed bc else ⌜bc = null⌝ }}
    := by
  have K := H.code
  have := K.node_type; have := K.leafSecret_type; have := C.balancedCache_type
  have := K.hasher_type; have := C.newBalancedCache_unfold
  let b := if uint.Z (W8 10) < uint.Z st.Depth' then (W8 10 : w8) else st.Depth'
  let s := st.Depth' - b
  have hb : b.toNat = min 10 st.Depth'.toNat := by
    unfold b
    split
    · rename_i h
      change (10 : Int) < st.Depth'.toNat at h
      change 10 = min 10 _
      exact (min_eq_left (by omega)).symm
    · rename_i h
      change ¬ (10 : Int) < st.Depth'.toNat at h
      exact (min_eq_right (by omega)).symm
  have hs' : s.toNat = st.Depth'.toNat - b.toNat := by
    unfold s; rw [BitVec.toNat_sub]; omega
  have hsb : s.toNat + b.toNat = st.Depth'.toNat := by omega
  iintro %Φ ⟨#Hpkg, #Hstart, #Hend, #HeU, Hpk, Hls⟩ HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply wpMinBottom (W8 10) st.Depth'
  by_cases hlim : st.Depth'.toNat ≤ 30
  case neg =>
    have hhi : uint.Z (W8 20) < uint.Z s := by change (20 : Int) < s.toNat; omega
    unfold s b at hhi
    simp only [hlim, hhi, _root_.decide_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe; ipureintro; rfl
  have hlo : ¬ uint.Z (W8 20) < uint.Z s := by change ¬ (20 : Int) < s.toNat; omega
  unfold s b at hlo
  simp only [hlim, hlo, decide_false, ↓reduceIte]
  wp_auto
  have hm : 2 ^ s.toNat ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) (by omega)
  have hm0 := Nat.two_pow_pos s.toNat
  have hu : (W64 (uint.Z s)).toNat = s.toNat := by word
  have hcount : sint.Z (W64 1 <<< W64 (uint.Z s)) = (↑(2 ^ s.toNat : Nat) : Int) := by
    have hs1 := shift_toNat (W64 1) _ _ hu (by rw [show (W64 1 : w64).toNat = 1 from rfl]; omega)
    rw [show (W64 1 : w64).toNat = 1 from rfl, Nat.one_mul] at hs1
    word
  rw [show (if uint.Z (W8 10) < uint.Z st.Depth' then (W8 10 : w8) else st.Depth') = b from rfl,
    show st.Depth' - b = s from rfl]
  wp_apply wp_slice_make2 (V := node) (st := node.ty.SliceType) (t := node.ty) _
    $$ [] as %roots ⟨Hroots, -⟩
  · ipureintro; omega
  let m := 2 ^ s.toNat
  rw [show sint.nat (W64 1 <<< W64 (uint.Z s)) = m by simp only [sint.nat, hcount]; omega]
  ihave %Hrl := ownSlice_len _ _ _ $$ Hroots
  have hrl : sint.Z roots.len = m := by
    have h : (List.replicate m (zero_val node)).length = (sint.Z roots.len).toNat := Hrl.1
    rw [List.length_replicate] at h; omega
  iapply wp_fupd
  let R := fun j i => BtcLean.Shrincs.fxmssNode sk i (255 - j) pkSeed true st.Depth'.toNat
  let row := fun k => nodeRow k (R s.toNat) ++ List.replicate (m - k) (zero_val node)
  have rowlen : ∀ k ≤ m, (row k).length = m := by
    intro k hk; simp [row, nodeRow]; omega
  ihave IH : iprop(∃ (k kk : w64) (fst : GoSlice),
      "j" ∷ j_ptr ↦ kk ∗ "i" ∷ i_ptr ↦ k ∗ "first" ∷ first_ptr ↦ fst ∗
      "Hpk" ∷ pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
      "Hls" ∷ ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
      "Hroots" ∷ roots ↦* row (sint.Z k).toNat ∗
      "Hfirst" ∷ (if sint.Z k = 0 then iprop(True) else
        cachedRows st sk pkSeed 0 s.toNat b.toNat fst) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ m⌝)
      $$ [j i first Hpk Hls Hroots]
  · iexists _, _, _
    iframe
    simp only [row, show sint.Z (W64 0) = 0 from rfl, Int.toNat_zero, nodeRow,
      List.range_zero, List.map_nil, Nat.sub_zero, List.nil_append, ↓reduceIte]
    iframe
    ipureintro; exact ⟨trivial, by omega, by omega⟩
  wp_for IH
  by_cases Hif : sint.Z k < sint.Z roots.len
  · simp only [Hif, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z roots.len := ⟨Hk.1, Hif⟩
    set a := (sint.Z k).toNat with ha
    have ham : a < m := by omega
    have hlookup : (row a)[a]? = some (zero_val node) := by
      simp [row, nodeRow, show 0 < m - a by omega]
    simp only [hk, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index (t := node.ty) roots (sint.Z k) _ _ (zero_val node) hk.1
      $$ [Hroots] as Hroots
    · iframe; ipureintro; exact hlookup
    have shift : W64 0 <<< W64 (uint.Z s) = W64 0 := by simp
    have add (x : w8) : W8 0 + x = x := BitVec.zero_add x
    have bor : W64 0 ||| k = k := BitVec.zero_or
    rw [shift, add, add, bor]
    have hak : k.toNat = a := by word
    wp_apply wpFxmssSubtreeRows H M HP PL pkSeed pk dk ls sk dl st k s hs
      (by omega) hD (by rw [hak]; exact ham) hsk hpk
      $$ [Hpk Hls] as %rows ⟨Hpk, Hls, %rl, %root, Hrows, %Htop, Hroot, Htail⟩
    · iframe Hstart Hend; iframe
    rw [hak]
    ihave %Hrl' := ownSlice_len _ _ _ $$ Hrows
    have hne := (List.getElem?_eq_some_iff.mp Htop).choose
    have hh : rl.length = (sint.Z rows.len).toNat := Hrl'.1
    have hb' : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z rows.len := by
      rw [show sint.Z (W64 0) = 0 from rfl]; omega
    simp only [hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index (t := node.ty.SliceType) rows (sint.Z (W64 0)) _ _ root
      hb'.1 $$ [Hrows] as Hrows
    · iframe; ipureintro; exact Htop
    ihave %Htl := ownSlice_len _ _ _ $$ Hroot
    have htl : 1 = (sint.Z root.len).toNat := Htl.1
    have hb'' : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z root.len := by
      rw [show sint.Z (W64 0) = 0 from rfl]; omega
    simp only [hb'', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index (t := node.ty) root (sint.Z (W64 0)) _ _
      (array.mk 16 (ofU8 (R s.toNat a))) hb''.1 $$ [Hroot] as Hroot
    · unfold R; iframe; ipureintro; rfl
    imod ownSlice_persist $$ Hrows with #Hrows
    imod ownSlice_persist $$ Hroot with #Hroot
    simp only [hk, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index (t := node.ty) roots (sint.Z k) _ _ $$ [Hroots] with Hroots
    · iframe; ipureintro; rw [rowlen _ (by omega)]; omega
    have hstep : (row a).set (sint.Z k).toNat (array.mk 16 (ofU8 (R s.toNat a))) =
        row (a + 1) := by
      have hrow : (nodeRow a (R s.toNat)).length = a := by simp [nodeRow]
      unfold row
      rw [← ha, List.set_append_right _ _ (by omega), hrow, Nat.sub_self,
        show m - a = m - (a + 1) + 1 by omega, List.replicate_succ, List.set_cons_zero]
      simp only [nodeRow, List.range_succ, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
    rw [hstep]
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    have hkne : sint.Z (k + W64 1) ≠ 0 := by omega
    by_cases hz : k = W64 0
    · simp only [hz, _root_.decide_true]
      wp_auto
      wp_for_post
      iframe
      iexists (W64 0 + W64 1), (W64 0), rows
      have ha0 : a = 0 := by rw [ha, hz]; rfl
      subst k
      rw [ite_eq_right hkne, show (sint.Z (W64 0 + W64 1)).toNat = a + 1 by omega,
        ha0, show st.Depth'.toNat - s.toNat = b.toNat by omega]
      iframe
      isplitl [Htail]
      · unfold cachedRows
        iexists rl, root
        iframe Hrows Hroot; iframe; ipureintro; exact Htop
      ipureintro; omega
    simp only [hz, decide_false]
    wp_auto
    wp_for_post
    iframe
    iexists (k + W64 1), k, fst
    have hk0 : sint.Z k ≠ 0 := by word
    rw [ite_eq_right hkne, ite_eq_right hk0,
      show (sint.Z (k + W64 1)).toNat = a + 1 by omega]
    iframe
    ipureintro; omega
  simp only [Hif, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hend : (sint.Z k).toNat = m := by omega
  rw [hend, show row m = nodeRow m (R s.toNat) by simp [row],
    ite_eq_right (show sint.Z k ≠ 0 by omega)]
  have hlen : sint.Z (W64 (uint.Z (s + W8 1))) = ↑(s.toNat + 1) := by
    have : (s + W8 1).toNat = s.toNat + 1 := by
      rw [BitVec.toNat_add, show (W8 1 : w8).toNat = 1 by rfl]; omega
    simp only [uint.Z, this]
    exact sint_W64_nat _ (by omega)
  wp_apply wp_slice_make2 (V := GoSlice) (st := node.ty.SliceType.SliceType)
    (t := node.ty.SliceType) _ $$ [] as %top ⟨Hrows, -⟩
  · ipureintro; omega
  rw [show sint.nat (W64 (uint.Z (s + W8 1))) = s.toNat + 1 by simp only [sint.nat, hlen]; omega]
  icases (balancedCache_fields C «$r0_ptr» _ _).1 $$ «$r0» with
    ⟨Hi, Hd, Hlv, Hsplit, Hb, Ht, Hu, Hidx, Hn, %Hnn⟩
  simp only
  ihave %Htop := ownSlice_len _ _ _ $$ Hrows
  have htl : sint.Z top.len = s.toNat + 1 := by
    have h1 : (List.replicate (s.toNat + 1) (zero_val GoSlice)).length =
        (sint.Z top.len).toNat := Htop.1
    rw [List.length_replicate] at h1
    omega
  have hsi : sint.Z (W64 (uint.Z s)) = s.toNat := by word
  have hbt : 0 ≤ sint.Z (W64 (uint.Z s)) ∧ sint.Z (W64 (uint.Z s)) < sint.Z top.len := by omega
  simp only [hbt, _root_.and_self, ↓reduceIte]
  rw [hsi]
  wp_apply wp_store_slice_index (t := node.ty.SliceType) top (s.toNat : Int) _ _
    $$ [Hrows] with Hrows
  · iframe; ipureintro; simp
  wp_auto
  wp_apply wpNewHasher K H.sha H.generic M pk pkSeed dk $$ [Hpk] as %t ⟨Hpk, Hr⟩
  · iframe
  ipersist Hi
  ipersist Hd
  ipersist Hlv
  ipersist Hsplit
  ipersist Hb
  ipersist Ht
  ihave IH : iprop(∃ (k : w64) (rl : List GoSlice) (row : GoSlice),
      "d" ∷ d_ptr ↦ k ∗ "Hrows" ∷ top ↦* rl ∗ "Hr" ∷ hasherRep marshaledSha256 t pkSeed ∗
      "Hrow" ∷ row ↦* nodeRow (2 ^ (sint.Z k + 1).toNat) (R (sint.Z k + 1).toNat) ∗
      "Htail" ∷ rowsBelow rl (sint.Z k + 1).toNat s.toNat R ∗
      "%Hk" ∷ ⌜-1 ≤ sint.Z k ∧ sint.Z k < s.toNat ∧ rl.length = s.toNat + 1 ∧
        rl[(sint.Z k + 1).toNat]? = some row⌝)
      $$ [d Hrows Hr Hroots]
  · iexists (W64 (uint.Z s) - W64 1),
      ((List.replicate (s.toNat + 1) (zero_val GoSlice)).set (s.toNat : Int).toNat roots), roots
    have hkm : sint.Z (W64 (uint.Z s) - W64 1) = s.toNat - 1 := by word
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
    have hap : a < s.toNat := by omega
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    have hbs : 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) < sint.Z top.len := by omega
    simp only [hbs, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index (t := node.ty.SliceType) top (sint.Z (k + W64 1)) _ _
      row hbs.1 $$ [Hrows] with Hrows
    · iframe; ipureintro; rw [hk1]; exact Hk.2.2.2
    unfold go.shiftCount
    wp_auto
    simp only [show ¬ sint.Z k < sint.Z (W64 0) by word, decide_false]
    wp_auto
    have hb' : 2 ^ a ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
    have hfirst : (W64 0 <<< k).toNat = 0 := by rw [BitVec.shiftLeft_eq']; simp
    have hdepth : (W8 0 + W8 (sint.Z k)).toNat = a := by
      rw [BitVec.toNat_add, show (W8 0 : w8).toNat = 0 by rfl]
      simp only [W8, BitVec.toNat_ofInt]; omega
    have hP : ∀ i < 2 ^ a, R a i = BtcLean.Shrincs.hashH pkSeed
        (.fxmssTree (255 - (W8 0 + W8 (sint.Z k)).toNat) ((W64 0 <<< k).toNat + i))
        (R (a + 1) (2 * i) ++ R (a + 1) (2 * i + 1)) := by
      intro i _
      rw [hfirst, Nat.zero_add, hdepth]
      exact fxmss_parent _ _ _ _ _ _ (.inl rfl) (by omega) (by omega)
    rw [show (sint.Z k + 1).toNat = a + 1 by omega, pow_succ, Nat.mul_comm (2 ^ a) 2]
    wp_apply wpFxmssFold marshaledSha256 H t pkSeed row (W64 0 <<< k) (W8 0 + W8 (sint.Z k))
      (2 ^ a) (by rw [hfirst, Nat.zero_add]; exact hb') (R (a + 1)) (R a)
      (fun _ => BtcLean.Shrincs.fxmssNode_length ..) hP
      $$ [Hr Hrow] as %next ⟨Hr, Hprev, Hnext⟩
    · iframe
    imod ownSlice_persist $$ Hprev with #Hprev
    have hbk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z top.len := by omega
    simp only [hbk, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index (t := node.ty.SliceType) top (sint.Z k) _ _ $$ [Hrows] with Hrows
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
  imod ownSlice_persist $$ Hrows with #Hrows
  imod ownSlice_persist $$ Hrow with #Hrow
  imodintro
  iapply HΦ
  iframe Hpk Hls
  unfold ownBalanced balancedGeometry
  iexists s, b, top, fst, (0 : w64), null
  rw [show (0 : w64).toNat = 0 from rfl]
  iframe Hi Hd Hlv Hsplit Hb Ht
  iframe Hu Hidx Hn Hfirst
  isplitr
  · ipureintro; exact hsb
  isplitl [Htail]
  · unfold cachedRows
    iexists rl, row
    rw [hend, show ((-1 : Int) + 1).toNat = 0 from rfl]
    have he := Hk.2.2.2
    rw [hend, show ((-1 : Int) + 1).toNat = 0 from rfl] at he
    simp only [nodeRow, R, pow_zero, List.range_one, List.map_cons, List.map_nil,
      Nat.zero_mul, Nat.zero_add]
    iframe Hrows Hrow; iframe; ipureintro; exact he
  unfold pendingRows; rw [ite_eq_left rfl]; itrivial

end ShrincsGo
end Perennial
