import Shrincs.Chains
import Shrincs.SliceFacts
import Shrincs.ForsLanes

/-!
  # Secret nodes of a WOTS key

  Both WOTS schemes fill a zeroed array with PRF outputs four nodes at a time.
  The last batch of a 35-chain key writes only three nodes. The outer loop counts
  batches while the output invariant counts nodes, capped at the number of chains.

  Checked claims:
  - `wpChainSecrets` proves that the array holds the PRF output for each chain
    in increasing chain order.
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

private theorem wpMinBatch (k b : Nat) (hk : k ≤ 35) (hb : b < k) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.min [go.int, go.int])) (Val #(W64 4)))
        (Val #(W64 (k : Int) - W64 (b : Int))))
    {{ RET #(W64 ((min 4 (k - b) : Nat) : Int)); True }} := by
  iintro %Φ _ HΦ
  wp_func_call
  wp_call
  rw [show W64 (k : Int) - W64 (b : Int) = W64 ((k - b : Nat) : Int) by
    rw [Nat.cast_sub (by omega)]; word, sint_W64_nat _ (by omega),
    show sint.Z (W64 4) = 4 from rfl]
  by_cases h : (4 : Int) < ((k - b : Nat) : Int)
  · rw [_root_.decide_eq_true h, Nat.min_eq_left (by omega)]
    wp_auto
    iapply HΦ $$ %trivial
  rw [_root_.decide_eq_false h, Nat.min_eq_right (by omega)]
  wp_auto
  iapply HΦ $$ %trivial

set_option maxHeartbeats 2000000 in
-- The outer batch loop contains separate loops for filling and copying the lanes.
/-- Running `chainSecrets` on a zeroed buffer of 32 or 35 nodes writes the
PRF at address `adr c` into node `c` and preserves the hasher, address and seed. -/
theorem wpChainSecrets (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (adrs : Loc) (layer idx ty w1 : Nat) (da : DFrac)
    (adr : Nat → BtcLean.Shrincs.Address)
    (hadr : ∀ c, (adr c).toBytes = BtcLean.Shrincs.Address.pack layer idx ty w1 c 0)
    (skSeed : Loc) (sk : List UInt8) (dk : DFrac) (hsk : sk.length = 16)
    (x : GoSlice) (k : Nat) (hk : k = 32 ∨ k = 35) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 (adr 0).toBytes) : GoArray w8 22) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
        x ↦* List.replicate (16 * k) (W8 0) : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"chainSecrets"))
        (Val #adrs)) (Val #skSeed)) (Val #x))
    {{ RET #(); hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 (adr 0).toBytes) : GoArray w8 22) ∗
        skSeed ↦{dk} (array.mk 16 (ofU8 sk) : GoArray w8 16) ∗
        x ↦* ofU8 (BtcLean.Shrincs.concat ((List.range k).map fun c =>
          BtcLean.Shrincs.prf pkSeed sk (adr c))) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type; have := K.lanes_type
  iintro %Φ ⟨#Hpkg, Hr, Ha, Hsk, Hx⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  icases hasherRep_lanes marshaled t pkSeed $$ Hr with ⟨%lv0, Hr⟩
  wp_apply wpSetPrefixRep K marshaled t pkSeed lv0 adrs (ofU8 (adr 0).toBytes) da
    (by simp [ofU8, BtcLean.Shrincs.Address.toBytes_length]) $$ [Hr Ha] as ⟨Hr, Ha⟩
  · iframe
  ihave %Hlen := ownSlice_len _ _ _ $$ Hx
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hx
  have hx : sint.Z x.len = ((16 * k : Nat) : Int) := by
    have h1 : (List.replicate (16 * k) (W8 0)).length = (sint.Z x.len).toNat := Hlen.1
    simp only [List.length_replicate] at h1
    have := Hlen.2
    omega
  have hdiv : BitVec.sdiv x.len (W64 16) = W64 (k : Int) := by
    rw [show x.len = W64 ((16 * k : Nat) : Int) by rw [← hx]; word]
    rcases hk with rfl | rfl <;> rfl
  set head := array.mk 16 ((ofU8 (adr 0).toBytes).take 16) with hhead
  set secret := fun c => BtcLean.Shrincs.prf pkSeed sk (adr c) with hsecret
  ihave IH : iprop(∃ (b : Nat) (lv : lanes),
      "base" ∷ base_ptr ↦ W64 (b : Int) ∗
      "Hx" ∷ x ↦* (ofU8 (BtcLean.Shrincs.concat ((List.range (min b k)).map secret)) ++
        List.replicate (16 * k - 16 * min b k) (W8 0)) ∗
      "Hr" ∷ hasherLanesRep marshaled t pkSeed lv ∗
      "%Hb" ∷ ⌜b ≤ k + 3 ∧ lv.head' = head⌝) $$ [base Hx Hr]
  · iexists 0, { lv0 with head' := head }
    iframe
    ipureintro; exact ⟨by omega, rfl⟩
  wp_for IH
  obtain ⟨hbk, hhd⟩ := Hb
  have hbz := sint_W64_nat b (by omega)
  have hkz := sint_W64_nat k (by omega)
  rw [hdiv]
  by_cases hlt : sint.Z (W64 (b : Int)) < sint.Z (W64 (k : Int))
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    rw [hdiv]
    wp_apply wpMinBatch k b (by omega) (by omega)
    set cnt := min 4 (k - b) with hcnt
    have hcnt4 : cnt ≤ 4 := by omega
    have hcz := sint_W64_nat cnt (by omega)
    ihave JH : iprop(∃ (m : Nat) (iv : w64) (lv : lanes),
        "ri" ∷ «$range_i_ptr» ↦ W64 (m : Int) ∗ "i" ∷ i_ptr ↦ iv ∗
        "Hr" ∷ hasherLanesRep marshaled t pkSeed lv ∗
        "%Hm" ∷ ⌜m ≤ cnt ∧ lv.head' = head ∧ ∀ i' < m, lv.tail'.arr[i']? =
          some (array.mk 48 (ShrincsLanes.laneTail (b + i') 0 sk))⌝) $$ [«$range_i» i Hr]
    · iexists 0, _, lv
      iframe
      ipureintro; exact ⟨by omega, hhd, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    wp_for JH
    obtain ⟨hmc, hhd', htl⟩ := Hm
    ihave %Hlv := hasherLanesRep_len marshaled t pkSeed lv $$ Hr
    have hmz := sint_W64_nat m (by omega)
    by_cases hml : sint.Z (W64 (m : Int)) < sint.Z (W64 (cnt : Int))
    · simp only [hml, _root_.decide_true, ↓reduceIte]
      wp_auto
      rw [show W64 (b : Int) + W64 (m : Int) = W64 ((b + m : Nat) : Int) by
        apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
        push_cast; omega, sint_W64_nat _ (by omega)]
      wp_apply wpLanesSetNilRep K marshaled t pkSeed lv m (by omega)
        (W16 ((b + m : Nat) : Int)) (W32 0) skSeed sk dk hsk $$ [Hr Hsk] as ⟨Hr, Hsk⟩
      · iframe
      wp_for_post
      rw [show W64 (m : Int) + W64 1 = W64 ((m + 1 : Nat) : Int) by
        apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
        push_cast; omega]
      iframe
      iexists m + 1, W64 (m : Int), _
      iframe
      ipureintro
      refine ⟨by omega, hhd', ?_⟩
      intro i' hi'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
      · rw [List.getElem?_set_ne (by omega)]; exact htl i' hi'
      · rw [List.getElem?_set_self (by omega)]
        rw [show (W16 ((b + i' : Nat) : Int)).toNat = b + i' by
          simp only [W16, BitVec.toNat_ofInt]; omega]
    simp only [hml, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    rw [show m = cnt by omega] at htl
    obtain ⟨-, hlt4, hlo4, hpk⟩ := Hlv
    wp_apply wpCompressRep marshaled H t pkSeed lv cnt hcnt4 $$ [Hpkg Hr] as Hr
    · iframe
    set pre := ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) with hpre
    set lw := compressLanes pre lv cnt with hlw
    have hout : ∀ i' < cnt, lw.out'.arr[i']? =
        some (array.mk 16 (ofU8 (secret (b + i')))) := by
      intro i' hi'
      obtain ⟨hti1, hti2⟩ := List.getElem?_eq_some_iff.mp (htl i' hi')
      simp only [hlw, compressLanes]
      rw [List.getElem?_eq_getElem (by simp [compressOuts]; omega),
        compressOuts_getElem pre lv cnt i' hi' (by omega), hti2, hhd']
      have hha : head.arr =
          ofU8 ((BtcLean.Shrincs.Address.pack layer idx ty w1 0 0).take 16) := by
        rw [hhead, hadr]; simp only [ofU8, List.map_take]
      rw [hha]
      exact congrArg (fun a => some (array.mk 16 a : GoArray w8 16))
        (compressLane_hashF pkSeed hpk layer idx ty w1 (b + i') 0 sk (by omega) hsk _ (hadr _))
    rw [show min b k = b by omega]
    ihave CP : iprop(∃ (j : Nat) (iv : w64),
        "rc" ∷ «$range_i_ptr» ↦ W64 (j : Int) ∗ "i" ∷ i_ptr ↦ iv ∗
        "Hx" ∷ x ↦* (ofU8 (BtcLean.Shrincs.concat ((List.range (b + j)).map secret)) ++
          List.replicate (16 * k - 16 * (b + j)) (W8 0)) ∗
        "%Hj" ∷ ⌜j ≤ cnt⌝) $$ [«$range_i» i Hx]
    · iexists 0, _
      iframe
      ipureintro; omega
    wp_for CP
    have hjz := sint_W64_nat j (by omega)
    by_cases hjl : sint.Z (W64 (j : Int)) < sint.Z (W64 (cnt : Int))
    · simp only [hjl, _root_.decide_true, ↓reduceIte]
      wp_auto
      rw [show (W64 (b : Int) + W64 (j : Int)) * W64 16 =
          W64 ((16 * (b + j) : Nat) : Int) by
        apply BitVec.eq_of_toNat_eq
        simp only [W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofInt]
        push_cast; omega, sint_W64_nat _ (by omega)]
      simp only [show 0 ≤ ((16 * (b + j) : Nat) : Int) ∧
        ((16 * (b + j) : Nat) : Int) ≤ sint.Z x.len ∧ sint.Z x.len ≤ sint.Z x.cap from
          ⟨by omega, by omega, Hwf.2⟩, _root_.and_self, ↓reduceIte]
      wp_auto
      rw [hjz, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
      icases hasherLanesRep_out marshaled t pkSeed lw $$ Hr with ⟨Ho, Hrw⟩
      have hlook := hout j (by omega)
      icases array_acc (V := node) (t.[hasher, go!"lanes"].[lanes, go!"out"]) (j : Int) _ _
        lw.out' _ (by omega) hlook $$ Ho with ⟨Oe, Ow⟩
      wp_auto
      have hPr : ∀ p ∈ (List.range (b + j)).map secret, p.length = 16 := by
        intro p hp
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
        exact BtcLean.Shrincs.prf_length ..
      have hBl : (ofU8 (BtcLean.Shrincs.concat ((List.range (b + j)).map secret)) ++
          List.replicate (16 * k - 16 * (b + j)) (W8 0)).length = 16 * k := by
        simp only [List.length_append, List.length_replicate, ofU8, List.length_map,
          BtcLean.Shrincs.concat_length_of_forall hPr, List.length_range]
        omega
      wp_apply wpCopyChunkInto x _ (16 * (b + j)) (by rw [hBl]; omega)
        (arrayIndexRef node (j : Int) t.[hasher, go!"lanes"].[lanes, go!"out"])
        (ofU8 (secret (b + j))) (DFrac.own 1)
        (by simp [ofU8, hsecret, BtcLean.Shrincs.prf_length]) $$ [Hx Oe] as %_ ⟨Hx, Oe⟩
      · iframe
      ihave Ho := Ow $$ %_ Oe
      rw [show ((j : Int)).toNat = j from rfl, list_set_lookup_self _ _ _ hlook]
      ihave Hr := Hrw $$ Ho
      rw [tips_step (16 * k) _ hPr _ (b + j) (by omega) (by simp),
        show (List.range (b + j)).map secret ++ [secret (b + j)] =
          (List.range (b + j + 1)).map secret by
          rw [List.range_succ, List.map_append, List.map_singleton]]
      wp_for_post
      iframe
      iexists j + 1, W64 (j : Int)
      rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by
        apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
        push_cast; omega]
      iframe
      ipureintro; omega
    simp only [hjl, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_for_post
    rw [show b + j = min (b + 4) k by omega,
      show W64 (b : Int) + W64 4 = W64 ((b + 4 : Nat) : Int) by
        apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
        push_cast; omega]
    iframe
    iexists b + 4, lw
    iframe
    ipureintro
    exact ⟨by omega, hhd'⟩
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [show min b k = k by omega, Nat.sub_self, List.replicate_zero, List.append_nil]
  ihave Hr := hasherLanesRep_rep marshaled t pkSeed lv $$ Hr
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
