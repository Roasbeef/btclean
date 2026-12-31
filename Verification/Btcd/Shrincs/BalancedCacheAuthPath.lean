import Shrincs.BalancedBuildSub
import Shrincs.BalancedCopy
import Shrincs.FxmssSign
import Perennial.Golang.Theory.IfJoin

/-!
  # Reading the balanced FXMSS authentication path

  A hit keeps the current subtree. A miss either consumes a completed build
  from its channel or computes the requested subtree. The signer can also
  launch a worker for the next subtree. The worker reads only immutable
  cache fields, and each channel carries rows for a single subtree.

  Checked claims:
  * `wpBalancedCacheAuthPath` copies the specification siblings in order and
    reestablishes ownership of the cache, including any pending build.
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

private theorem buildFields (C : CacheCode) (bp : Loc) (i : w64) (ch : Loc) :
    (bp ↦ subtreeBuild.mk i ch : IProp GF) ⊢
    (structFieldRef subtreeBuild go!"subIndex" bp ↦ i ∗
      structFieldRef subtreeBuild go!"done" bp ↦ ch ∗ ⌜bp ≠ null⌝) := by
  have := C.subtreeBuild_type
  rw [typedPointsto_unseal_eq]
  simp only [typedPointstoDef]
  iintro ⟨⟨Ha, Hb, -⟩, %Hn⟩
  iframe
  ipureintro; exact Hn

set_option maxHeartbeats 3200000 in
-- Go checks three sources for a subtree, then may launch a worker before the copy loop.
/-- A cached balanced signature reads the same siblings as a fresh traversal
and leaves a valid cache for the next signature. -/
theorem wpBalancedCacheAuthPath (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HP : SliceToNodePtrContract (GF := GF)) (PL : ParLeavesContract (GF := GF) marshaledSha256)
    (C : CacheCode) (pkSeed : List UInt8) (pk ls : Loc) (sk : List UInt8) (st : Structure)
    (bc : Loc) (path : GoSlice) (i : w64) (hs : st.Shape' = W8 1)
    (hD : st.Depth'.toNat ≤ 32) (hi : i.toNat < 2 ^ st.Depth'.toNat)
    (hsk : sk.length = 16) (hpk : pkSeed.length = 16) :
    {{ (sha256Pkg ∗ chainStartsState ∗ chainEndsState ∗
        pk ↦□ (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ls ↦□ leafSecret.mk (array.mk 16 (ofU8 sk)) st ∗
        ownBalanced st sk pkSeed bc ∗
        path ↦* List.replicate (st.Depth'.toNat * 16) (zero_val w8) : IProp GF) }}
      (App (App (App (App (Val (bc @!! go.GoType.PointerType balancedCache.ty @!! go!"authPath"))
        (Val #path)) (Val #pk)) (Val #ls)) (Val #i))
    {{ RET #(); ownBalanced st sk pkSeed bc ∗
        path ↦* ofU8 (BtcLean.Shrincs.concat ((List.range st.Depth'.toNat).map fun l =>
          BtcLean.Shrincs.fxmssNode sk ((i.toNat >>> l) ^^^ 1)
            (255 - st.Depth'.toNat + l) pkSeed true st.Depth'.toNat)) }}
    := by
  have K := H.code
  have := K.node_type; have := K.leafSecret_type; have := C.balancedCache_type
  have := C.subtreeBuild_type
  iintro %Φ ⟨#Hpkg, #Hstart, #Hend, #Hpk, #Hls, Hbc, Hpath⟩ HΦ
  unfold ownBalanced balancedGeometry
  icases Hbc with ⟨%s, %b, %top, %sub, %old, %next, %hd,
    ⟨#Hri, #Hrd, #Hlv, #Hs, #Hb⟩, #Ht, Hu, Hi, Hn, Htop, Hsub, Hnext⟩
  wp_method_call
  wp_call
  wp_auto
  rw [cacheLocal i st.Depth' hD hi]
  let q := i >>> W64 (uint.Z b)
  have hq : q.toNat < 2 ^ s.toNat := cacheIndex i s b (by rw [hd]; exact hi)
  iapply wp_fupd
  ipersist c
  ipersist ls
  ipersist pkSeed
  ipersist subIndex
  wp_if_join (fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (new : GoSlice) (nxt : Loc),
      structFieldRef balancedCache go!"sub" bc ↦ new ∗
      structFieldRef balancedCache go!"subIndex" bc ↦ q ∗
      structFieldRef balancedCache go!"next" bc ↦ nxt ∗
      cachedRows st sk pkSeed q.toNat s.toNat b.toNat new ∗
      pendingRows st sk pkSeed s b nxt)) with [Hu Hi Hn Hsub Hnext]
  · isplitr
    · itrivial
    iexists sub, next
    iframe
  · by_cases hnil : next = null
    · simp only [hnil, _root_.decide_true]
      wp_auto
      wp_apply wpBalancedBuildSub H M HP PL C pkSeed pk ls sk st bc s b q hs hd hD hq hsk hpk
        $$ [] as %new Hnew
      · unfold balancedGeometry; iframe Hstart Hend Hpk Hls Hri Hrd Hlv Hs Hb
      isplitr
      · itrivial
      iexists new, null
      iframe
    unfold pendingRows
    rw [ite_eq_right hnil]
    icases Hnext with ⟨%j, %ch, %γ, #Hj, #Hch, #Hbag⟩
    simp only [hnil, decide_false]
    wp_auto
    by_cases hj : j = q
    · subst j
      simp only [q, _root_.decide_true]
      wp_auto
      wp_apply wp_bag_receive (t := node.ty.SliceType.SliceType) γ ch
        (cachedRows st sk pkSeed q.toNat s.toNat b.toNat) $$ [] as %new Hnew
      · iexact Hbag
      isplitr
      · itrivial
      iexists new, null
      iframe
      rw [ite_eq_left rfl]; itrivial
    unfold q at hj
    simp only [hj, decide_false]
    wp_auto
    wp_apply wpBalancedBuildSub H M HP PL C pkSeed pk ls sk st bc s b q hs hd hD hq hsk hpk
      $$ [] as %new Hnew
    · unfold balancedGeometry; iframe Hstart Hend Hpk Hls Hri Hrd Hlv Hs Hb
    isplitr
    · itrivial
    iexists new, null
    iframe
    rw [ite_eq_left rfl]; itrivial
  iintro %v ⟨%hv, %new, %nxt, Hu, Hi, Hn, Hrows, Hnext⟩
  subst v
  wp_auto
  ipersist «local»
  ipersist half
  ipersist lastSub
  wp_bind (If _ _ (App (Val doExecute) (Val #())))
  iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (next' : Loc),
      structFieldRef balancedCache go!"next" bc ↦ next' ∗ pendingRows st sk pkSeed s b next'))
    $$ [Hn Hnext]
  · by_cases hnil : nxt = null
    case neg =>
      simp only [hnil, decide_false]
      wp_auto
      isplitr
      · itrivial
      iexists nxt; iframe
    subst nxt
    simp only [_root_.decide_true]
    wp_auto
    wp_if_destruct
    swap
    · isplitr
      · itrivial
      iexists null; iframe
    have hlast := Hif
    wp_if_destruct
    swap
    · isplitr
      · itrivial
      iexists null; iframe
    wp_if_destruct
    swap
    · isplitr
      · itrivial
      iexists null; iframe
    wp_apply chan.wp_make2 (V := GoSlice) $$ [] as %ch %γ ⟨#Hch, -, Hoc⟩
    · ipureintro; decide
    have hq1 : (q + W64 1).toNat < 2 ^ s.toNat := by
      change (q.toNat : Int) < ((W64 1 <<< W64 (uint.Z s) - W64 1).toNat : Int) at hlast
      rw [cacheMask s (by omega)] at hlast
      rw [BitVec.toNat_add, show (W64 1 : w64).toNat = 1 from rfl]
      omega
    imod start_bag (cachedRows st sk pkSeed (q + W64 1).toNat s.toNat b.toNat)
      _ ch γ trivial $$ Hch Hoc with #Hbag
    icases buildFields C «$r0_ptr» (q + W64 1) ch $$ «$r0» with ⟨Hidx, Hdone, %Hnn⟩
    ipersist Hidx
    ipersist Hdone
    ipersist b
    wp_apply wp_fork $$ []
    · wp_auto
      wp_apply wpBalancedBuildSub H M HP PL C pkSeed pk ls sk st bc s b (q + W64 1)
        hs hd hD hq1 hsk hpk $$ [] as %rows Hmsg
      · unfold balancedGeometry; iframe Hstart Hend Hpk Hls Hri Hrd Hlv Hs Hb
      wp_apply wp_bag_send (t := node.ty.SliceType.SliceType) γ ch rows
        (cachedRows st sk pkSeed (q + W64 1).toNat s.toNat b.toNat) $$ [$Hbag $Hmsg]
      itrivial
    isplitr
    · itrivial
    iexists «$r0_ptr»
    iframe
    unfold pendingRows
    rw [ite_eq_right Hnn]
    iexists (q + W64 1), ch, γ
    iframe Hidx Hdone Hbag
  iintro %v ⟨%hv, %next', Hn, Hnext⟩
  subst v
  wp_auto
  let f := fun l => BtcLean.Shrincs.fxmssNode sk ((i.toNat >>> l) ^^^ 1)
    (255 - st.Depth'.toNat + l) pkSeed true st.Depth'.toNat
  have hf : ∀ l, (f l).length = 16 := fun _ => BtcLean.Shrincs.fxmssNode_length ..
  have : ∀ i d p rows, Persistent (cachedRows (GF := GF) st sk pkSeed i d p rows) := by
    intro i d p rows
    unfold cachedRows rowsBelow; infer_instance
  icases Hrows with #Hrows
  icases Htop with #Htop
  ihave IH : iprop(∃ (r lv : w8),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "level" ∷ level_ptr ↦ lv ∗
      "Hu" ∷ structFieldRef balancedCache go!"sub" bc ↦ new ∗
      "Hpath" ∷ path ↦* pathFilled f st.Depth'.toNat r.toNat ∗
      "%Hrng" ∷ ⌜r.toNat ≤ st.Depth'.toNat⌝)
      $$ [«$range_i» level Hu Hpath]
  · iexists (zero_val w8), (zero_val w8)
    rw [show (zero_val w8 : w8).toNat = 0 from rfl]
    simp only [pathFilled, pathFront, Nat.sub_zero, List.range_zero, List.map_nil,
      BtcLean.Shrincs.concat, List.flatten_nil, ofU8, List.nil_append]
    iframe
    ipureintro; omega
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z st.Depth'
  · have hr : r.toNat < st.Depth'.toNat := by simp only [uint.Z] at hlt; omega
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    let d := st.Depth' - r
    let j := i >>> W64 (uint.Z r) ^^^ W64 1
    have hd' : d.toNat = st.Depth'.toNat - r.toNat := by
      unfold d; rw [BitVec.toNat_sub]; omega
    have hj : j.toNat = (i.toNat >>> r.toNat) ^^^ 1 := shr_xor1_u64 i r
    have hrng : j.toNat < 2 ^ d.toNat := by
      rw [hj]
      apply Nat.xor_lt_two_pow _ (Nat.one_lt_two_pow (by omega))
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r.toNat),
        ← Nat.pow_add, show d.toNat + r.toNat = st.Depth'.toNat by omega]
      exact hi
    have hp : 2 ^ d.toNat ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
    wp_if_join (fun v => iprop(⌜v = executeVal⌝ ∗
        structFieldRef balancedCache go!"sub" bc ↦ new ∗ ∃ p : Loc,
        x_ptr ↦ p ∗ p ↦□ (array.mk 16 (ofU8 (f r.toNat)) : GoArray w8 16)))
      with [Hu depth sibling x]
    · have hb : s.toNat < d.toNat := by change (s.toNat : Int) < d.toNat at Hif; omega
      let k := d - s
      have hk : k.toNat = d.toNat - s.toNat := by unfold k; rw [BitVec.toNat_sub]; omega
      have hq' : q.toNat = i.toNat >>> b.toNat := by
        unfold q
        rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
          show (W64 (uint.Z b)).toNat = b.toNat by word]
      have hsib : q.toNat * 2 ^ k.toNat ≤ j.toNat ∧
          j.toNat - q.toNat * 2 ^ k.toNat < 2 ^ k.toNat := by
        rw [hj, hq']; exact cacheSibling _ _ _ _ (by omega) (by omega)
      let off := j - (q <<< W64 (uint.Z k))
      have hoff : sint.Z off = (↑(j.toNat - q.toNat * 2 ^ k.toNat) : Int) := by
        have hsh := shift_toNat q (W64 (uint.Z k)) k.toNat (by word) (by omega)
        unfold off
        word
      icases cachedRows_acc st sk pkSeed q.toNat s.toNat b.toNat new k off _
        ⟨by omega, by omega⟩ hsib.2 hoff $$ Hrows with ⟨%rl, %row, #Hrl, %hrl, %hrj, %hrb, #Hx⟩
      unfold k d at hrl
      unfold off j q k d at hrb
      simp only [hrl, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index (t := node.ty.SliceType) new (sint.Z (W64 (uint.Z k))) rl
        DFrac.discard row hrl.1 $$ [] as -
      · iframe Hrl; ipureintro; exact hrj
      simp only [hrb, _root_.and_self, ↓reduceIte]
      wp_auto
      isplitr
      · itrivial
      iframe Hu
      iexists (sliceIndexRef node (sint.Z off) row)
      iframe
      rw [Nat.add_sub_of_le hsib.1,
        show 255 - (s.toNat + k.toNat) = 255 - st.Depth'.toNat + r.toNat by omega, hj]
      iexact Hx
    · have hb : d.toNat ≤ s.toNat := by change ¬ (s.toNat : Int) < d.toNat at Hif; omega
      have hj' : sint.Z j = j.toNat := by word
      icases cachedRows_acc st sk pkSeed 0 0 s.toNat top d j j.toNat
        ⟨by omega, hb⟩ hrng hj' $$ Htop with ⟨%rl, %row, #Hrl, %hrl, %hrj, %hrb, #Hx⟩
      unfold d at hrl
      unfold j at hrb
      simp only [hrl, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index (t := node.ty.SliceType) top (sint.Z (W64 (uint.Z d))) rl
        DFrac.discard row hrl.1 $$ [] as -
      · iframe Hrl; ipureintro; exact hrj
      simp only [hrb, _root_.and_self, ↓reduceIte]
      wp_auto
      isplitr
      · itrivial
      iframe Hu
      iexists (sliceIndexRef node (sint.Z j) row)
      iframe
      rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add, hj,
        show 255 - d.toNat = 255 - st.Depth'.toNat + r.toNat by omega]
      iexact Hx
    iintro %v ⟨%hv, Hu, %p, x, #Hp⟩
    subst v
    wp_auto
    ihave %Hlen := ownSlice_len $$ Hpath
    ihave %Hcap := ownSlice_wf $$ Hpath
    have hl : (pathFilled f st.Depth'.toNat r.toNat).length = (sint.Z path.len).toNat := Hlen.1
    rw [pathFilled_length f hf _ _ hr.le] at hl
    have hmul : W64 (uint.Z r) * W64 16 = W64 ((r.toNat * 16 : Nat) : Int) := by word
    rw [hmul]
    have hcut : 0 ≤ sint.Z (W64 ((r.toNat * 16 : Nat) : Int)) ∧
        sint.Z (W64 ((r.toNat * 16 : Nat) : Int)) ≤ sint.Z path.len ∧
        sint.Z path.len ≤ sint.Z path.cap := by
      rw [sint_W64_nat _ (by omega)]; omega
    simp only [hcut, _root_.and_self, ↓reduceIte]
    wp_auto
    wp_apply wpWriteCachedSibling path p f _ _ hf hr (by omega) $$ [Hpath] as %_ Hpath
    · iframe Hp; iframe
    wp_for_post
    iframe
    iexists (r + W8 1), r
    have hr1 : (r + W8 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W8 1 : w8).toNat = 1 from rfl]; omega
    rw [hr1]
    iframe; ipureintro; omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have he : r.toNat = st.Depth'.toNat := by simp only [uint.Z] at hlt; omega
  rw [he, pathFilled, Nat.sub_self, Nat.zero_mul, List.replicate_zero, List.append_nil]
  imodintro
  iapply HΦ
  isplitr [Hpath]
  swap
  · unfold pathFront f; iexact Hpath
  iexists s, b, top, new, q, next'
  iframe Hri Hrd Hlv Hs Hb Ht Htop Hrows
  iframe
  ipureintro; exact hd

end ShrincsGo
end Perennial
