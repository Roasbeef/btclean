import Shrincs.FxmssSign
import Shrincs.FxmssNode
import Shrincs.Fxmss
import Shrincs.Parallel
import Shrincs.NewHasher

/-!
  # The FXMSS authentication path

  Go visits siblings from the root down and writes them into the signature
  from the end backwards. A partial path has one zero slot per remaining
  level, followed by the siblings already computed, in signature order.

  Checked claims:
  * `wpWriteSibling` fills the rightmost zero slot.
  * `wpFxmssAuthPath` appends the authentication path from the specification.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

/-- The empty slots precede the siblings already computed on the walk from the root. -/
def partialPath (f : Nat → List UInt8) (d k : Nat) : List w8 :=
  List.replicate (k * 16) (zero_val w8) ++
    ofU8 (BtcLean.Shrincs.concat (((List.range d).drop k).map f))

/-- Each sibling occupies 16 bytes throughout the path traversal. -/
theorem partialPath_length (f : Nat → List UInt8) (hf : ∀ i, (f i).length = 16)
    (d k : Nat) (hk : k ≤ d) : (partialPath f d k).length = d * 16 := by
  have h : ∀ x ∈ ((List.range d).drop k).map f, x.length = 16 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hf i
  simp only [partialPath, List.length_append, List.length_replicate, ofU8, List.length_map,
    BtcLean.Shrincs.concat_length_of_forall h, List.length_drop, List.length_range]
  omega

private theorem partialPath_step (f : Nat → List UInt8) (d k : Nat) (hk : k < d) :
    partialPath f d k = List.replicate (k * 16) (zero_val w8) ++
      (ofU8 (f k) ++ ofU8 (BtcLean.Shrincs.concat (((List.range d).drop (k+1)).map f))) := by
  unfold partialPath
  rw [List.drop_eq_getElem_cons (by simpa using hk : k < (List.range d).length),
    List.getElem_range, List.map_cons]
  simp only [BtcLean.Shrincs.concat, List.flatten_cons, ofU8, List.map_append]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Copying the next sibling to byte offset `16 * k` leaves `k` empty slots. -/
theorem wpWriteSibling (path : GoSlice) (p : Loc) (f : Nat → List UInt8) (d k : Nat)
    (hf : ∀ i, (f i).length = 16) (hk : k < d) (hd : d ≤ 255) :
    {{ (path ↦* partialPath f d (k + 1) ∗
        p ↦ (array.mk 16 (ofU8 (f k)) : GoArray w8 16) : IProp GF) }}
      (App (App (Val #(functions go.copy [go.byte.SliceType]))
        (Val #(slice.slice path w8 (W64 ((k * 16 : Nat) : Int)) path.len)))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) p) (W64 16 - W64 0)
          (W64 16 - W64 0))))
    {{ (n : w64), RET #n; path ↦* partialPath f d k }} := by
  iintro %Φ ⟨Hpath, Hp⟩ HΦ
  ihave %Hlen := ownSlice_len $$ Hpath
  have hlen : (partialPath f d (k + 1)).length = (sint.Z path.len).toNat := Hlen.1
  rw [partialPath_length f hf _ _ hk] at hlen
  have hcut : 0 ≤ sint.Z (W64 ((k * 16 : Nat) : Int)) ∧
      sint.Z (W64 ((k * 16 : Nat) : Int)) ≤ sint.Z path.len := by
    rw [sint_W64_nat _ (by omega)]; omega
  let zeros := List.replicate (k * 16) (zero_val w8)
  have splitPath (tail : List w8) := ownSlice_split_all (GF := GF) (V := w8)
    _ path (DFrac.own 1) (zeros ++ tail) hcut
  have hz : zeros.length = k * 16 := List.length_replicate ..
  simp only [sint_nat_W64_nat (k * 16) (by omega), List.take_left' hz,
    List.drop_left' hz] at splitPath
  let tail := ofU8 (BtcLean.Shrincs.concat (((List.range d).drop (k+1)).map f))
  have hs : partialPath f d (k + 1) = zeros ++ (List.replicate 16 (zero_val w8) ++ tail) := by
    simp only [partialPath, Nat.add_mul, Nat.one_mul, List.replicate_add, List.append_assoc,
      zeros, tail]
  rw [hs]
  icases (splitPath _).1 $$ Hpath with ⟨Hpre, Htail⟩
  have ws := array_window (V := w8) (GF := GF) p 16 0 16 (ofU8 (f k)) (DFrac.own 1)
    (by omega) le_rfl (by omega)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at ws
  icases ws $$ Hp with ⟨Hs, -⟩
  rw [show sint.Z (W64 0) = 0 from rfl]
  wp_apply wp_slice_copy_int (V := w8) _ _ _ _ _ $$ [Htail Hs] as %r ⟨-, Htail, -⟩
  · iframe
  have hfk : (ofU8 (f k)).length = 16 := by simp [ofU8, hf]
  rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le hfk.le, hfk,
    List.drop_left' (List.length_replicate ..),
    List.take_of_length_le (by simp [hfk])]
  iapply HΦ
  rw [partialPath_step f d k hk]
  iapply (splitPath _).2
  iframe

set_option maxHeartbeats 2000000 in
-- The traversal proves both child calls and reassembles their array and slice ownership.
/-- The uncached FXMSS path appends the siblings in leaf-to-root order and preserves
the hasher, public seed, leaf secret and prescribed layout. -/
theorem wpFxmssAuthPath (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (T : TreeCode) (t : Loc) (pkSeed : List UInt8) (sig : GoSlice) (bs : List UInt8)
    (pk : Loc) (dk : DFrac) (ls : Loc) (sk : List UInt8) (dl : DFrac)
    (tp : Loc) (st : Structure) (dt : DFrac) (leaf : Leaf) (hv : validStructure st)
    (hsk : sk.length = 16) (hpk : pkSeed.length = 16)
    (hin : FxmssNodeInRange st leaf.index'.toNat (255 - leaf.depth'.toNat)) :
    {{ (sha256Pkg ∗ hasherRep marshaledSha256 t pkSeed ∗ chainStartsState ∗ chainEndsState ∗
        sig ↦* ofU8 bs ∗ ownSliceCap w8 sig (DFrac.own 1) ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        tp ↦{dt} prescribedTree st : IProp GF) }}
      (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"fxmssAuthPath"))
        (Val #sig)) (Val #pk)) (Val #ls)) (Val #tp)) (Val #leaf))
    {{ (out : GoSlice), RET #out; hasherRep marshaledSha256 t pkSeed ∗
        out ↦* ofU8 (bs ++ BtcLean.Shrincs.concat ((List.range leaf.depth'.toNat).map fun l =>
          BtcLean.Shrincs.fxmssNode sk ((leaf.index'.toNat >>> l) ^^^ 1)
            (255 - leaf.depth'.toNat + l) pkSeed (decide (st.Shape' = W8 1)) st.Depth'.toNat)) ∗
        ownSliceCap w8 out (DFrac.own 1) ∗
        pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗ tp ↦{dt} prescribedTree st }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.leafSecret_type
  have := K.shape_type; have := K.structure_type
  have := T.tree_type; have := T.treeKind_type; have := T.leaf_type
  iintro %Φ ⟨#Hpkg, Hr, #Hstarts, #Hends, Hs, Hcap, Hpk, Hls, Htr⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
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
  have hroot : 0 < leaf.depth'.toNat → leaf.index'.toNat >>> leaf.depth'.toNat = 0 := by
    intro hp
    apply Nat.shiftRight_eq_zero
    by_cases h : st.Shape' = W8 1
    · simpa only [show 255 - (255 - leaf.depth'.toNat) = leaf.depth'.toNat by omega] using
        hin.2.2.1 h
    · exact lt_of_le_of_lt (hin.2.2.2 h) (Nat.one_lt_two_pow (by omega))
  ihave IH : iprop(∃ (r lv : w8) (ix : w64) (tr : Tree),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "depth" ∷ depth_ptr ↦ lv ∗
      "index" ∷ index_ptr ↦ ix ∗ "cur" ∷ cur_ptr ↦ tr ∗
      "Hpath" ∷ path ↦* partialPath f leaf.depth'.toNat (leaf.depth'.toNat - r.toNat) ∗
      "Hr" ∷ hasherRep marshaledSha256 t pkSeed ∗
      "Hpk" ∷ pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
      "Hls" ∷ ls ↦{dl} leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
      "%Hrng" ∷ ⌜r.toNat ≤ leaf.depth'.toNat⌝ ∗
      "%Hcursor" ∷ ⌜r.toNat < leaf.depth'.toNat →
        ix.toNat = leaf.index'.toNat >>> (leaf.depth'.toNat - r.toNat) ∧
        tr.kind' = st.Shape' ∧ tr.depth'.toNat = st.Depth'.toNat - r.toNat⌝)
      $$ [«$range_i» depth index cur Hpath Hr Hpk Hls]
  · iexists _, _, _, _
    iframe
    rw [show (zero_val w8 : w8).toNat = 0 from rfl]
    simp only [Nat.sub_zero, partialPath, List.drop_of_length_le (by simp :
      (List.range leaf.depth'.toNat).length ≤ leaf.depth'.toNat), List.map_nil,
      BtcLean.Shrincs.concat, List.flatten_nil, ofU8, List.append_nil, path]
    iframe
    isplit
    · ipureintro; omega
    · ipureintro; intro hp; exact ⟨(hroot hp).symm, rfl, rfl⟩
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z leaf.depth'
  · have hr : r.toNat < leaf.depth'.toNat := by
      simp only [uint.Z] at hlt; omega
    obtain ⟨hix, hkind, hdepth⟩ := Hcursor hr
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    have htv : tr.kind' = W8 0 ∨ tr.kind' = W8 1 ∧ tr.depth'.toNat ≤ 32 := by
      rw [hkind, hdepth]
      exact hv.imp_right (fun h => ⟨h.1, Nat.le_trans (Nat.sub_le ..) h.2⟩)
    wp_apply wpChildren T cur_ptr tr _ htv (by omega) $$ [cur] as cur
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
    have hbit := bit0_u64 (leaf.index' >>> W64 (uint.Z (leaf.depth' - r - W8 1)))
    rw [shiftRight_u64, hk64] at hbit
    rw [hke, Nat.shiftRight_succ] at hix
    have hchild : 2 * ix.toNat + 1 < 2 ^ 64 := by
      have := Nat.shiftRight_le leaf.index'.toNat k
      have := leaf.index'.isLt
      omega
    have hchild0 := shl1_u64 ix (by omega)
    have hchild1 := shl1_add1_u64 ix hchild
    have ht1 : (tr.depth' - W8 1).toNat = st.Depth'.toNat - (r.toNat + 1) := by
      rw [BitVec.toNat_sub, show (W8 1 : w8).toNat = 1 from rfl]; omega
    have hh : 255 - (r + W8 1).toNat = 255 - leaf.depth'.toNat + k := by omega
    have hsib := fxmssSibling_inRange st _ _ k hin (by omega)
    have hu (hun : st.Shape' ≠ W8 1) : leaf.index'.toNat >>> k ≤ 1 :=
      Nat.le_trans (Nat.shiftRight_le _ _) (hin.2.2.2 hun)
    have hut (hun : st.Shape' ≠ W8 1) (hk0 : 0 < k) : leaf.index'.toNat >>> k = 0 :=
      Nat.shiftRight_eq_zero _ _ (lt_of_le_of_lt (hin.2.2.2 hun) (Nat.one_lt_two_pow (by omega)))
    ihave %Hplen := ownSlice_len $$ Hpath
    ihave %Hpwf := ownSlice_wf $$ Hpath
    have hplen : (partialPath f leaf.depth'.toNat (leaf.depth'.toNat - r.toNat)).length =
        (sint.Z path.len).toNat := Hplen.1
    rw [partialPath_length f hf _ _ (by omega)] at hplen
    have hbd : 0 ≤ sint.Z (W64 ((k * 16 : Nat) : Int)) ∧
        sint.Z (W64 ((k * 16 : Nat) : Int)) ≤ sint.Z path.len ∧
        sint.Z path.len ≤ sint.Z path.cap := by
      rw [sint_W64_nat _ (by omega)]; omega
    let left := prescribedTree ⟨tr.kind', tr.depth' - W8 1⟩
    let right := if tr.kind' = W8 1 then left else zero_val Tree
    by_cases he : leaf.index'.toNat >>> k % 2 = 0
    · simp only [hbit.mpr he, _root_.decide_true]
      wp_auto
      have hi : (ix <<< W64 1 + W64 1).toNat = (leaf.index'.toNat >>> k) ^^^ 1 := by
        rw [Nat.xor_one_of_even (Nat.even_iff.mpr he)]; omega
      have hrk : right.kind' = st.Shape' := by
        unfold right
        split
        · exact hkind
        · rename_i hn
          rcases hv with h | ⟨h, _⟩
          · exact h.symm
          · exact absurd (hkind.trans h) hn
      have hrd : right.depth'.toNat =
          if st.Shape' ≠ W8 1 ∧ (ix <<< W64 1 + W64 1).toNat = 1 then 0
          else st.Depth'.toNat - (r + W8 1).toNat := by
        by_cases hb : st.Shape' = W8 1
        · rw [show right = left from ite_eq_left (hkind.trans hb), hr1,
            ite_eq_right (by simp only [hb, ne_eq, not_true_eq_false, _root_.false_and,
              not_false_eq_true])]
          exact ht1
        · have := hu hb
          rw [show right = zero_val Tree from ite_eq_right (by rwa [hkind]),
            ite_eq_left ⟨hb, by omega⟩]
          rfl
      wp_apply wpFxmssNode H M HP PL T t pkSeed pk dk ls sk dl st r_ptr right _
        (ix <<< W64 1 + W64 1) (r + W8 1) hv hsk hpk (by rwa [hi, hh]) hrk hrd
        $$ [Hr Hpk Hls r] as ⟨Hr, Hpk, Hls, -⟩
      · iframe Hstarts Hends; iframe
      rw [hi, hh, mul, hk8]
      simp only [hbd, _root_.and_self, ↓reduceIte]
      wp_auto
      rw [hke]
      wp_apply wpWriteSibling path sibling_ptr f leaf.depth'.toNat k hf hk hd
        $$ [Hpath sibling] as %n Hpath
      · iframe
      wp_for_post
      iframe
      iexists (r + W8 1), r, (ix <<< W64 1), left
      rw [hr1, show leaf.depth'.toNat - (r.toNat + 1) = k by omega]
      iframe
      isplit
      · ipureintro; omega
      ipureintro
      intro hnext
      refine ⟨by omega, ?_⟩
      exact ⟨hkind, ht1⟩
    · simp only [mt hbit.mp he, decide_false]
      wp_auto
      have hi : (ix <<< W64 1).toNat = (leaf.index'.toNat >>> k) ^^^ 1 := by
        rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))]; omega
      have hld : left.depth'.toNat =
          if st.Shape' ≠ W8 1 ∧ (ix <<< W64 1).toNat = 1 then 0
          else st.Depth'.toNat - (r + W8 1).toNat := by
        rw [ite_eq_right (by omega), hr1]
        exact ht1
      wp_apply wpFxmssNode H M HP PL T t pkSeed pk dk ls sk dl st l_ptr left _
        (ix <<< W64 1) (r + W8 1) hv hsk hpk (by rwa [hi, hh]) hkind hld
        $$ [Hr Hpk Hls l] as ⟨Hr, Hpk, Hls, -⟩
      · iframe Hstarts Hends; iframe
      rw [hi, hh, mul, hk8]
      simp only [hbd, _root_.and_self, ↓reduceIte]
      wp_auto
      rw [hke]
      wp_apply wpWriteSibling path sibling_ptr f leaf.depth'.toNat k hf hk hd
        $$ [Hpath sibling] as %n Hpath
      · iframe
      wp_for_post
      iframe
      iexists (r + W8 1), r, (ix <<< W64 1 + W64 1), right
      rw [hr1, show leaf.depth'.toNat - (r.toNat + 1) = k by omega]
      iframe
      isplit
      · ipureintro; omega
      ipureintro
      intro hnext
      refine ⟨by omega, ?_⟩
      have hb : st.Shape' = W8 1 := by
        by_contra h
        have := hut h (by omega)
        omega
      rw [show right = left from ite_eq_left (hkind.trans hb)]
      exact ⟨hkind, ht1⟩
  · have hr : r.toNat = leaf.depth'.toNat := by simp only [uint.Z] at hlt; omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    rw [hr, Nat.sub_self]
    simp only [partialPath, Nat.zero_mul, List.replicate_zero, List.nil_append, List.drop_zero]
    ihave Hs := (splitOut _).2 $$ [Hpre Hpath]
    · iframe
    iapply HΦ
    rw [show ∀ z, ofU8 (bs ++ z) = ofU8 bs ++ ofU8 z from fun _ => List.map_append ..]
    iframe

end
end ShrincsGo
end Perennial
