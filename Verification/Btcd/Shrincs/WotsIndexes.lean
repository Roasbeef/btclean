import Shrincs.Base2b

/-!
  # WOTS-TW message indexes

  `wotsTWIndexes(msg)` maps a 16-byte message digest to the 35 WOTS-TW chain
  indexes: 32 four-bit digits from `base2b`, then three four-bit digits of
  the checksum `480 - sum`, most significant first. The proof reuses
  `wpBase2b` on the first 32 entries of the index array, then follows the
  checksum loop and the checksum-digit loop. The checksum loop's 32-bit
  subtraction never wraps, since every digit is below 16 and so the running
  sum stays at most `15 * 32 = 480`.

  Checked claims:
  - `wpWotsTWIndexes`: Go's `wotsTWIndexes` returns the spec's
    `wotsTwMessageToIndexes` of the message, each index as a 32-bit word.
  - `checksum_step`: one step of the checksum loop does not wrap.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open BtcLean.Shrincs
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- If every digit is below 16, the first `k` digits sum to at most `15 * k`. -/
theorem sum_take_le (D : List Nat) (h : ∀ d ∈ D, d < 16) (k : Nat) :
    (D.take k).sum ≤ 15 * k := by
  induction D generalizing k with
  | nil => simp
  | cons a D ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons]
      have := h a (by simp)
      have := ih (fun d hd => h d (by simp [hd])) k
      omega

/-- Subtracting a digit `d` from the checksum word `480 - S` gives
`480 - (S + d)` when `S + d ≤ 480`, so the 32-bit subtraction does not wrap. -/
theorem checksum_step (S d : Nat) (h : S + d ≤ 480) :
    (BitVec.ofNat 32 (480 - S) - BitVec.ofNat 32 d : BitVec 32) =
      BitVec.ofNat 32 (480 - (S + d)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Setting entry `34 - rn` of a 32-word prefix followed by the three checksum
slots, filled for positions above `2 - rn`, to `g (2 - rn)` fills one more slot. -/
theorem tail_set (A : List w32) (hA : A.length = 32) (g : Nat → w32) (rn : Nat) (hr : rn < 3) :
    (A ++ (List.range 3).map (fun p => if 2 - p < rn then g p else W32 0)).set (34 - rn)
        (g (2 - rn)) =
      A ++ (List.range 3).map (fun p => if 2 - p < rn + 1 then g p else W32 0) := by
  rw [List.set_append_right _ _ (by omega), hA]
  congr 1
  interval_cases rn <;> simp [List.range_succ]
/-- Entry `34 - rn` of a 32-word prefix followed by the partly filled checksum
slots is still zero. -/
theorem tail_get (A : List w32) (hA : A.length = 32) (g : Nat → w32) (rn : Nat) (hr : rn < 3) :
    (A ++ (List.range 3).map (fun p => if 2 - p < rn then g p else W32 0))[34 - rn]? =
      some (W32 0) := by
  rw [List.getElem?_append_right (by omega), hA]
  interval_cases rn <;> simp [List.range_succ]
/-- Shifting a 32-bit word right by `s` and masking with 15 gives the low four
bits of `c >>> s`. -/
theorem digit4 (c : Nat) (s : w64) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 c >>> s &&& W32 15 : w32) = BitVec.ofNat 32 ((c >>> s.toNat) % 16) := by
  apply BitVec.eq_of_toNat_eq
  have h15 : (W32 15 : w32).toNat = 2 ^ 4 - 1 := rfl
  rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod, BitVec.ushiftRight_eq',
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have : (c >>> s.toNat) % 16 < 2 ^ 32 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt this]
section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- For every 16-byte message array, `wotsTWIndexes` returns the 35-entry
array of the spec's `wotsTwMessageToIndexes` of the message bytes, each index
as a 32-bit word, and gives the message array back. -/
theorem wpWotsTWIndexes (K : ShrincsCode) (msg : Loc) (m : List w8) (dq : DFrac)
    (hm : m.length = 16) :
    {{ (typedPointsto msg (array.mk 16 m : GoArray w8 16) dq : IProp GF) }}
      (App (Val (@! wotsTWIndexes)) (Val #msg))
    {{ RET #(array.mk 35 ((wotsTwMessageToIndexes (toU8 m)).map (fun d => BitVec.ofNat 32 d)) :
        GoArray w32 35);
        typedPointsto msg (array.mk 16 m : GoArray w8 16) dq }} := by
  have := K.wotsTWIndexes_unfold; have := K.node_type
  wp_start as Hm
  wp_auto
  simp (disch := decide) only [TxscriptHash.sint_W64_lit]
  have wm := array_window (V := w8) (GF := GF) msg 16 0 16 m dq (by omega) (by omega) (by norm_num)
  have wi := array_window (V := w32) (GF := GF) idx_ptr 35 0 32 (zero_val (GoArray w32 35)).arr
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wm wi
  icases wm $$ Hm with ⟨Hms, Hmw⟩
  icases wi $$ idx with ⟨His, Hiw⟩
  wp_apply wpBase2b K _ _ dq (W64 4) _ (List.take 32 (zero_val (GoArray w32 35)).arr)
    (by decide) (by decide) $$ [Hms His] with ⟨Hms, His⟩
  · iframe
  rw [show List.take 16 m = m from List.take_of_length_le (by omega)]
  ihave Hm := Hmw $$ %m %hm Hms
  rw [show List.drop 16 m = [] from List.drop_of_length_le (by omega), List.append_nil]
  have hz : (List.take 32 (List.replicate 35 (zero_val w32))).length = 32 := by simp
  rw [hz]
  set D := BtcLean.Shrincs.base2b (toU8 m) 4 32 with hD
  have hDlen : D.length = 32 := base2b_length ..
  have hDlt : ∀ d ∈ D, d < 16 := fun d hd => base2b_lt _ _ _ d hd
  ihave %Hlen := ownSlice_len $$ His
  ihave IH : iprop(∃ (k : w64) (kv : w32),
      "i" ∷ i_ptr ↦ k ∗ "v" ∷ v_ptr ↦ kv ∗
      "checksum" ∷
        checksum_ptr ↦ (BitVec.ofNat 32 (480 - (D.take (sint.Z k).toNat).sum) : w32) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 32⌝) $$ [i v checksum]
  · iexists _, _
    iframe
    simp only [sint.Z]
    rw [show (BitVec.toInt (W64 0)).toNat = 0 from rfl]
    simp only [List.take_zero, List.sum_nil, Nat.sub_zero]
    rw [show (W32 480 : w32) = 480#32 from rfl]
    iframe
    ipureintro; decide
  wp_for IH
  have h32 : sint.Z (W64 32 - W64 0) = 32 := rfl
  rw [h32]
  wp_if_destruct
  · have Hbound : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z (W64 32 - W64 0) :=
      ⟨Hk.1, by rw [h32]; exact Hif⟩
    simp only [Hbound, _root_.and_self, ↓reduceIte]
    have hkD : (sint.Z k).toNat < D.length := by omega
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    wp_apply wp_load_slice_index _ (sint.Z k) _ _ (BitVec.ofNat 32 D[(sint.Z k).toNat]) Hk.1
      $$ [His] with His
    · iframe; ipureintro; simp [List.getElem?_map, List.getElem?_eq_getElem hkD]
    wp_for_post
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    have hsum : (D.take ((sint.Z k).toNat + 1)).sum =
        (D.take (sint.Z k).toNat).sum + D[(sint.Z k).toNat] := by
      rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hkD]; simp
    have hle := sum_take_le D hDlt ((sint.Z k).toNat + 1)
    rw [checksum_step _ _ (by omega)]
    iframe
    iexists (k + W64 1), _
    iframe
    rw [hk1, show (sint.Z k + 1).toNat = (sint.Z k).toNat + 1 by omega, hsum]
    iframe
    ipureintro; omega
  have hk32 : (sint.Z k).toNat = 32 := by omega
  rw [hk32, List.take_of_length_le (by omega)]
  ihave Hidx := Hiw $$ %_ %(by simp [hDlen]) His
  have hz3 : List.drop 32 (zero_val (GoArray w32 35)).arr = [W32 0, W32 0, W32 0] := rfl
  rw [hz3]
  set cs := 480 - D.sum with hcs
  ihave IH3 : iprop(∃ (r iv : w64),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "i" ∷ i_ptr ↦ iv ∗
      "Hidx" ∷ idx_ptr ↦ (array.mk 35 (D.map (fun d => BitVec.ofNat 32 d) ++
        (List.range 3).map (fun p => if 2 - p < (sint.Z r).toNat then
          BitVec.ofNat 32 ((cs >>> (4 * (2 - p))) % 16) else W32 0)) : GoArray w32 35) ∗
      "%Hr" ∷ ⌜0 ≤ sint.Z r ∧ sint.Z r ≤ 3⌝) $$ [«$range_i» i Hidx]
  · iexists _, _
    iframe
    simp only [zero_val, ZeroVal.zeroValDef]
    simp only [show sint.Z (0 : w64) = 0 from rfl, Int.toNat_zero, Nat.not_lt_zero, ↓reduceIte]
    iframe
    ipureintro; decide
  wp_for IH3
  have h3 : sint.Z (W64 3) = 3 := rfl
  rw [h3]
  wp_if_destruct
  · have hr4 : 0 ≤ sint.Z (W64 4 * r) ∧ sint.Z (W64 4 * r) = 4 * sint.Z r := by
      constructor <;> word
    wp_apply wp_shiftCount_int (W64 4 * r) $$ []
    · ipureintro; exact hr4.1
    have h34 : sint.Z (W64 34 - r) = 34 - sint.Z r := by word
    have hrn : (sint.Z r).toNat < 3 := by omega
    have hb : 0 ≤ sint.Z (W64 34 - r) ∧ sint.Z (W64 34 - r) < 35 := by omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    icases array_acc (V := w32) _ (sint.Z (W64 34 - r)) _ _ _ (W32 0) hb.1
      (by
        rw [show (sint.Z (W64 34 - r)).toNat = 34 - (sint.Z r).toNat by omega]
        exact tail_get _ (by simp [hDlen]) _ _ hrn) $$ Hidx with ⟨He, Hidx⟩
    wp_auto
    ihave Hidx := Hidx $$ %_ He
    wp_for_post
    have hr1 : sint.Z (r + W64 1) = sint.Z r + 1 := by word
    have hcs : cs < 2 ^ 32 := by omega
    rw [digit4 _ _ hcs, show (sint.Z (W64 34 - r)).toNat = 34 - (sint.Z r).toNat by omega]
    have hsh : (W64 4 * r).toNat = 4 * (2 - (2 - (sint.Z r).toNat)) := by
      have hrlt : r.toNat = (sint.Z r).toNat ∧ r.toNat < 3 := by
        have h1 := Hr.1
        have h2 := Hif
        simp only [sint.Z, BitVec.toInt_eq_toNat_cond] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;> omega
      rw [BitVec.toNat_mul, show (W64 4 : w64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hsh, tail_set _ (by simp [hDlen])
      (fun p => BitVec.ofNat 32 (cs >>> (4 * (2 - p)) % 16)) _ hrn]
    iframe
    iexists (r + W64 1), _
    iframe
    rw [hr1, show (sint.Z r + 1).toNat = (sint.Z r).toNat + 1 by omega]
    iframe
    ipureintro; omega
  have hr3 : (sint.Z r).toNat = 3 := by omega
  rw [hr3]
  have hspec : wotsTwMessageToIndexes (toU8 m) =
      D ++ (List.range 3).map (fun p => (cs >>> (4 * (2 - p))) % 16) := by
    have h1 : wotsTwChainCount1 = 32 := by decide
    have h2 : wotsTwChainCount2 = 3 := by decide
    have h3 : wotsTwChecksumMax = 480 := by decide
    simp only [wotsTwMessageToIndexes, h1, h2, h3, wotsTwChainBits]
    rfl
  have htail : (List.range 3).map (fun p => if 2 - p < 3 then
      BitVec.ofNat 32 ((cs >>> (4 * (2 - p))) % 16) else (W32 0 : w32)) =
      ((List.range 3).map (fun p => (cs >>> (4 * (2 - p))) % 16)).map
        (fun d => BitVec.ofNat 32 d) := by
    simp [List.range_succ]
  rw [htail, ← List.map_append, ← hspec]
  iapply HΦ $$ Hm
end
end ShrincsGo
end Perennial
