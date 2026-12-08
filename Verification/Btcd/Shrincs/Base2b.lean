import Shrincs.Code

/-!
  # `base2b`

  Go's `base2b(x, b, out)` fills `out` with the leading `len(out) * b` bits
  of `x` as `b`-bit digits, most significant first, reading bytes past the
  end of `x` as zero. It refills its accumulator one byte at a time in an
  inner `for bits < b` loop; the spec's `base2bLoop` refills
  `ceilDiv (b - bits) 8` bytes at once with `base2bRefill`. The outer loop
  invariant says that the digits written so far are the spec's, and that the
  spec's loop from Go's state `(j, bits, total)` produces the rest; the inner
  loop invariant says that the spec's pending refill, final byte position and
  final bit count do not change as Go reads one byte (`refill_step`).

  The triple assumes `1 ≤ b ≤ 32`, which the Go doc comment requires
  (`b <= 32`) and every caller meets, and fewer than `2 ^ 58` digits, so that
  the byte position cannot overflow an `int`. Under those, no Go arithmetic
  wraps: the accumulator stays below `2 ^ 39`.

  Checked claims:
  * `base2bLoop_succ`, `ceilDiv_sub_of_lt`, `ceilDiv_sub_of_le`,
    `refill_step`: one step of the spec loop, and one byte of Go's refill
    against the spec's pending refill.
  * `shl8_or_toNat`, `digit_eq`, `mask_toNat`: Go's word operations on the
    accumulator are the spec's natural-number operations.
  * `set_prefix`: storing digit `k` extends the written prefix by one.
  * `wpBase2b`: `base2b(x, b, out)` overwrites `out` with
    `BtcLean.Shrincs.base2b x b len(out)` and gives `x` back.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open BtcLean.Shrincs
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- One step of the spec's digit loop: it refills `ceilDiv (b - bits) 8`
bytes, emits the top `b` bits as a digit, and keeps the rest. -/
theorem base2bLoop_succ (x : List UInt8) (b r j bits total : Nat) :
    base2bLoop x b (r + 1) j bits total =
      (base2bRefill x (ceilDiv (b - bits) 8) j total >>> (bits + 8 * ceilDiv (b - bits) 8 - b)) ::
        base2bLoop x b r (j + ceilDiv (b - bits) 8) (bits + 8 * ceilDiv (b - bits) 8 - b)
          (base2bRefill x (ceilDiv (b - bits) 8) j total % 2 ^ (bits + 8 * ceilDiv (b - bits) 8 -
              b)) :=
  rfl

/-- While fewer than `b` bits are held, one more byte is still to be read. -/
theorem ceilDiv_sub_of_lt (b bits : Nat) (h : bits < b) :
    ceilDiv (b - bits) 8 = ceilDiv (b - (bits + 8)) 8 + 1 := by
  simp only [ceilDiv]; omega

/-- Once `b` bits are held, no byte is left to read. -/
theorem ceilDiv_sub_of_le (b bits : Nat) (h : b ≤ bits) : ceilDiv (b - bits) 8 = 0 := by
  simp only [ceilDiv]; omega

/-- Shifting a word below `2 ^ 56` left by 8 and or-ing in a byte is
`t * 256 + y`. -/
theorem shl8_or_toNat (t : w64) (y : w8) (h : t.toNat < 2 ^ 56) :
    (t <<< W64 8 ||| W64 (uint.Z y)).toNat = t.toNat * 256 + y.toNat := by
  simp only [W64, uint.Z, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.shiftLeft_eq',
    BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int, Int.reduceMod, Int.reduceToNat]
  have hy := y.isLt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : t.toNat * 2 ^ 8 <
        2 ^ 64),
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : y.toNat < 2 ^ 8)]
  omega
/-- One iteration of Go's inner refill loop, reading the byte `yv` at `j`
while fewer than `b` bits are held, leaves the spec's pending refill, the
final byte position and the final bit count unchanged. -/
theorem refill_step (x : List UInt8) (b j bits total yv : Nat) (hlt : bits < b)
    (hy : yv = (x.getD j 0).toNat) :
    base2bRefill x (ceilDiv (b - (bits + 8)) 8) (j + 1) (total * 256 + yv) =
        base2bRefill x (ceilDiv (b - bits) 8) j total ∧
      (j + 1) + ceilDiv (b - (bits + 8)) 8 = j + ceilDiv (b - bits) 8 ∧
      (bits + 8) + 8 * ceilDiv (b - (bits + 8)) 8 = bits + 8 * ceilDiv (b - bits) 8 := by
  rw [ceilDiv_sub_of_lt b bits hlt, hy]
  exact ⟨rfl, by omega, by omega⟩

/-- Go's digit `uint32(t >> s)` is the spec's `t >>> s`, as a 32-bit word. -/
theorem digit_eq (t s : w64) :
    W32 (uint.Z (t >>> s)) = BitVec.ofNat 32 (t.toNat >>> s.toNat) := by
  simp only [W32, uint.Z, BitVec.ofInt_natCast, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
/-- Masking `t` with `1 << s - 1` keeps `t % 2 ^ s`. -/
theorem mask_toNat (t s : w64) (hs : s.toNat < 64) :
    (t &&& (W64 1 <<< s - W64 1)).toNat = t.toNat % 2 ^ s.toNat := by
  have h1 : (W64 1 <<< s - W64 1).toNat = 2 ^ s.toNat - 1 := by
    have hp : 2 ^ s.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
    have hp1 : 1 ≤ 2 ^ s.toNat := Nat.one_le_two_pow
    simp only [W64, BitVec.shiftLeft_eq', BitVec.toNat_sub, BitVec.toNat_shiftLeft]
    simp only [Nat.shiftLeft_eq, BitVec.toNat_ofInt]
    norm_num
    omega
  rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
/-- Storing the `k`-th element of `D` (mapped by `f`) over a list that holds
the first `k` mapped elements of `D` followed by the rest of `os` extends the
prefix by one. -/
theorem set_prefix {α β : Type} (f : α → β) (D : List α) (os : List β) (k : Nat) (d : α)
    (hd : D[k]? = some d) (hk : k < os.length) :
    (List.map f (D.take k) ++ os.drop k).set k (f d) = List.map f (D.take (k + 1)) ++ os.drop (k +
        1) := by
  have hkD : k < D.length := by
    rcases List.getElem?_eq_some_iff.mp hd with ⟨h, _⟩; exact h
  rw [List.set_append_right _ _ (by simp)]
  simp only [List.length_map, List.length_take, Nat.min_eq_left hkD.le, Nat.sub_self]
  rw [List.take_add_one, hd]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := by omega), List.set_cons_zero]
section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

-- `irename` below names an inaccessible Iris hypothesis; the unused-tactic
-- linter cannot see that change and reports it as doing nothing.
set_option linter.unusedTactic false in
/-- For `1 ≤ b ≤ 32` and fewer than `2 ^ 58` output digits, `base2b(x, b, out)`
overwrites `out` with the spec's `base2b x b len(out)`, each digit as a 32-bit
word, and gives the input slice back unchanged. -/
theorem wpBase2b (K : ShrincsCode) (xs : GoSlice) (x : List w8) (dq : DFrac) (b : w64)
    (out : GoSlice) (os : List w32) (hb : 1 ≤ sint.Z b ∧ sint.Z b ≤ 32)
    (hn : os.length < 2 ^ 58) :
    {{ (xs ↦*{dq} x ∗ out ↦* os : IProp GF) }}
      (App (App (App (Val (@! base2b)) (Val #xs)) (Val #b)) (Val #out))
    {{ RET #(); xs ↦*{dq} x ∗
        out ↦* ((BtcLean.Shrincs.base2b (toU8 x) (sint.Z b).toNat os.length).map
          (fun d => BitVec.ofNat 32 d)) }} := by
  have := K.base2b_unfold
  wp_start as ⟨Hx, Ho⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Ho
  -- `i_ptr` is the range counter that `slice.forRange` allocates; `key_ptr`
  -- is the Go variable `i`, which each iteration overwrites with the key.
  rename_i key_ptr
  irename : (key_ptr ↦ zero_val w64 : IProp GF) => key
  ihave IH : iprop(∃ (k kk jw bw tw : w64),
      "i" ∷ i_ptr ↦ k ∗ "key" ∷ key_ptr ↦ kk ∗ "j" ∷ j_ptr ↦ jw ∗
      "bits" ∷ bits_ptr ↦ bw ∗
      "total" ∷ total_ptr ↦ tw ∗
      "Ho" ∷ out ↦* (((BtcLean.Shrincs.base2b (toU8 x) (sint.Z b).toNat os.length).take
          (sint.Z k).toNat).map (fun d => BitVec.ofNat 32 d) ++ os.drop (sint.Z k).toNat) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z out.len⌝ ∗
      "%Hst" ∷ ⌜0 ≤ sint.Z bw ∧ sint.Z bw < 8 ∧ tw.toNat < 2 ^ (sint.Z bw).toNat ∧
        0 ≤ sint.Z jw ∧ sint.Z jw ≤ 4 * sint.Z k ∧
        base2bLoop (toU8 x) (sint.Z b).toNat (os.length - (sint.Z k).toNat) (sint.Z jw).toNat
          (sint.Z bw).toNat tw.toNat =
          (BtcLean.Shrincs.base2b (toU8 x) (sint.Z b).toNat os.length).drop (sint.Z k).toNat⌝)
      $$ [i key j bits total Ho]
  · iexists _, _, _, _, _
    iframe
    simp only [BitVec.ofInt_ofNat, BitVec.toInt_zero, Int.toNat_zero, List.take_zero,
      List.map_nil, List.drop_zero, List.nil_append, Std.le_refl, _root_.true_and, mul_zero,
      tsub_zero]
    isplitl [Ho]
    · iexact Ho
    isplit
    · ipureintro; exact Hlen.2
    ipureintro
    simp only [zero_val, ZeroVal.zeroValDef, BtcLean.Shrincs.base2b]
    refine ⟨by word, by word, by word, by word, by word, ?_⟩
    rfl
  wp_for IH
  wp_if_destruct
  · have Hbound : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z out.len := ⟨Hk.1, Hif⟩
    simp only [Hbound, _root_.and_self, ↓reduceIte]
    set D := BtcLean.Shrincs.base2b (toU8 x) (sint.Z b).toNat os.length with hD
    have hDlen : D.length = os.length := base2b_length ..
    have hlt : (sint.Z k).toNat < (List.map (fun d => BitVec.ofNat 32 d)
        (List.take (sint.Z k).toNat D) ++ List.drop (sint.Z k).toNat os).length := by
      have hl2 : os.length = (sint.Z out.len).toNat := Hlen.1
      simp only [List.length_append, List.length_map, List.length_take, List.length_drop, hDlen]
      omega
    obtain ⟨v, Hv⟩ : ∃ v, (List.map (fun d => BitVec.ofNat 32 d)
        (List.take (sint.Z k).toNat D) ++ List.drop (sint.Z k).toNat os)[(sint.Z k).toNat]? =
          some v := ⟨_, List.getElem?_eq_getElem hlt⟩
    wp_apply wp_load_slice_index out (sint.Z k) _ _ v Hk.1 $$ [Ho] with Ho
    · iframe; ipureintro; exact Hv
    set X := toU8 x with hX
    set B := (sint.Z b).toNat with hB
    ihave IH2 : iprop(∃ (jw' bw' tw' : w64),
        "j" ∷ j_ptr ↦ jw' ∗ "bits" ∷ bits_ptr ↦ bw' ∗ "total" ∷ total_ptr ↦ tw' ∗
        "%Hin" ∷ ⌜0 ≤ sint.Z bw' ∧ sint.Z bw' < sint.Z b + 8 ∧
          tw'.toNat < 2 ^ (sint.Z bw').toNat ∧ 0 ≤ sint.Z jw' ∧
          base2bRefill X (ceilDiv (B - (sint.Z bw').toNat) 8) (sint.Z jw').toNat tw'.toNat =
            base2bRefill X (ceilDiv (B - (sint.Z bw).toNat) 8) (sint.Z jw).toNat tw.toNat ∧
          (sint.Z jw').toNat + ceilDiv (B - (sint.Z bw').toNat) 8 =
            (sint.Z jw).toNat + ceilDiv (B - (sint.Z bw).toNat) 8 ∧
          (sint.Z bw').toNat + 8 * ceilDiv (B - (sint.Z bw').toNat) 8 =
            (sint.Z bw).toNat + 8 * ceilDiv (B - (sint.Z bw).toNat) 8⌝) $$ [j bits total]
    · iexists _, _, _
      iframe
      ipureintro
      exact ⟨Hst.1, by omega, Hst.2.2.1, Hst.2.2.2.1, rfl, rfl, rfl⟩
    wp_for IH2
    wp_if_destruct
    · ihave %Hxlen := ownSlice_len $$ Hx
      wp_if_destruct
      · have Hjb : 0 ≤ sint.Z jw' ∧ sint.Z jw' < sint.Z xs.len :=
          ⟨Hin.2.2.2.1, by assumption⟩
        simp only [Hjb, _root_.and_self, ↓reduceIte]
        obtain ⟨y, Hy⟩ : ∃ y, x[(sint.Z jw').toNat]? = some y :=
          ⟨_, List.getElem?_eq_getElem (by
            have : x.length = (sint.Z xs.len).toNat := Hxlen.1
            omega)⟩
        wp_apply wp_load_slice_index xs (sint.Z jw') x dq y Hin.2.2.2.1 $$ [Hx] with Hx
        · iframe; ipureintro; exact Hy
        wp_for_post
        have hjw : sint.Z jw' ≤ 4 * sint.Z k + 4 := by
          have := Hin.2.2.2.2.2.1; have := Hst.2.2.2.2.1
          have : ceilDiv (B - (sint.Z bw).toNat) 8 ≤ 4 := by simp only [ceilDiv]; omega
          omega
        have hc4 : ceilDiv (B - (sint.Z bw).toNat) 8 ≤ 4 := by simp only [ceilDiv]; omega
        have hj1 : sint.Z (jw' + W64 1) = sint.Z jw' + 1 := by word
        have hb8 : sint.Z (bw' + W64 8) = sint.Z bw' + 8 := by word
        have hbw : (sint.Z bw').toNat < B := by omega
        have htw : tw'.toNat < 2 ^ 56 := lt_of_lt_of_le Hin.2.2.1
          (Nat.pow_le_pow_right (by decide) (by omega))
        iframe
        iexists _, _, _
        iframe
        ipureintro
        rw [hj1, hb8, shl8_or_toNat _ _ htw]
        obtain ⟨e1, e2, e3⟩ := refill_step X B (sint.Z jw').toNat (sint.Z bw').toNat tw'.toNat
          y.toNat hbw (by simp [hX, toU8, List.getD_eq_getElem?_getD, Hy])
        refine ⟨by omega, by omega, ?_, by omega, ?_, ?_, ?_⟩
        · rw [show (sint.Z bw' + 8).toNat = (sint.Z bw').toNat + 8 by omega, Nat.pow_add]
          have := (y).isLt
          omega
        · rw [show (sint.Z jw' + 1).toNat = (sint.Z jw').toNat + 1 by omega,
            show (sint.Z bw' + 8).toNat = (sint.Z bw').toNat + 8 by omega, e1, Hin.2.2.2.2.1]
        · rw [show (sint.Z jw' + 1).toNat = (sint.Z jw').toNat + 1 by omega,
            show (sint.Z bw' + 8).toNat = (sint.Z bw').toNat + 8 by omega, e2, Hin.2.2.2.2.2.1]
        · rw [show (sint.Z bw' + 8).toNat = (sint.Z bw').toNat + 8 by omega, e3,
            Hin.2.2.2.2.2.2]
      · wp_for_post
        have hjw : sint.Z jw' ≤ 4 * sint.Z k + 4 := by
          have := Hin.2.2.2.2.2.1; have := Hst.2.2.2.2.1
          have : ceilDiv (B - (sint.Z bw).toNat) 8 ≤ 4 := by simp only [ceilDiv]; omega
          omega
        have hc4 : ceilDiv (B - (sint.Z bw).toNat) 8 ≤ 4 := by simp only [ceilDiv]; omega
        have hj1 : sint.Z (jw' + W64 1) = sint.Z jw' + 1 := by word
        have hb8 : sint.Z (bw' + W64 8) = sint.Z bw' + 8 := by word
        have hbw : (sint.Z bw').toNat < B := by omega
        have htw : tw'.toNat < 2 ^ 56 := lt_of_lt_of_le Hin.2.2.1
          (Nat.pow_le_pow_right (by decide) (by omega))
        iframe
        iexists _, _, _
        iframe
        ipureintro
        rw [hj1, hb8, shl8_or_toNat _ _ htw]
        obtain ⟨e1, e2, e3⟩ := refill_step X B (sint.Z jw').toNat (sint.Z bw').toNat tw'.toNat
          (zero_val w8).toNat hbw (by
            have : x.length = (sint.Z xs.len).toNat := Hxlen.1
            rw [List.getD_eq_default _ _ (by simp only [hX, toU8, List.length_map]; omega)]
            rfl)
        refine ⟨by omega, by omega, ?_, by omega, ?_, ?_, ?_⟩
        · rw [show (sint.Z bw' + 8).toNat = (sint.Z bw').toNat + 8 by omega, Nat.pow_add]
          have := (zero_val w8).isLt
          omega
        · rw [show (sint.Z jw' + 1).toNat = (sint.Z jw').toNat + 1 by omega,
            show (sint.Z bw' + 8).toNat = (sint.Z bw').toNat + 8 by omega, e1, Hin.2.2.2.2.1]
        · rw [show (sint.Z jw' + 1).toNat = (sint.Z jw').toNat + 1 by omega,
            show (sint.Z bw' + 8).toNat = (sint.Z bw').toNat + 8 by omega, e2, Hin.2.2.2.2.2.1]
        · rw [show (sint.Z bw' + 8).toNat = (sint.Z bw').toNat + 8 by omega, e3,
            Hin.2.2.2.2.2.2]
    have hsh : 0 ≤ sint.Z (bw' - b) ∧ sint.Z (bw' - b) = sint.Z bw' - sint.Z b := by
      constructor <;> word
    wp_apply wp_shiftCount_int (bw' - b) $$ []
    · ipureintro; exact hsh.1
    simp only [Hbound, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index out (sint.Z k) _ _ $$ [Ho] with Ho
    · iframe; ipureintro; exact ⟨Hk.1, by omega⟩
    wp_apply wp_shiftCount_int (bw' - b) $$ []
    · ipureintro; exact hsh.1
    wp_for_post
    have hge : B ≤ (sint.Z bw').toNat := by omega
    have hcd := ceilDiv_sub_of_le B _ hge
    rw [hcd] at Hin
    obtain ⟨-, hlt8, -, hj0, hT, hJ, hBB⟩ := Hin
    simp only [base2bRefill, Nat.add_zero, Nat.mul_zero] at hT hJ hBB
    have hsN : (bw' - b).toNat = (sint.Z bw').toNat - B := by word
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    have hc4 : ceilDiv (B - (sint.Z bw).toNat) 8 ≤ 4 := by simp only [ceilDiv]; omega
    have hnk : os.length - (sint.Z k).toNat =
        (os.length - ((sint.Z k).toNat + 1)) + 1 := by
      have : os.length = (sint.Z out.len).toNat := Hlen.1
      omega
    have hloop := Hst.2.2.2.2.2
    rw [hnk, base2bLoop_succ] at hloop
    have hd0 : D[(sint.Z k).toNat]? = some ((base2bRefill X (ceilDiv (B - (sint.Z bw).toNat) 8)
        (sint.Z jw).toNat tw.toNat) >>> ((sint.Z bw).toNat + 8 * ceilDiv (B - (sint.Z
            bw).toNat) 8 - B)) := by
      rw [← List.head?_drop, ← hloop]; rfl
    have hdrop : List.drop ((sint.Z k).toNat + 1) D =
        base2bLoop X B (os.length - ((sint.Z k).toNat + 1)) ((sint.Z jw).toNat + ceilDiv (B -
            (sint.Z bw).toNat) 8)
          ((sint.Z bw).toNat + 8 * ceilDiv (B - (sint.Z bw).toNat) 8 - B) ((base2bRefill X
              (ceilDiv (B - (sint.Z bw).toNat) 8) (sint.Z jw).toNat tw.toNat) % 2 ^ ((sint.Z
                  bw).toNat + 8 * ceilDiv (B - (sint.Z bw).toNat) 8 - B)) := by
      rw [← List.drop_drop, ← hloop]; rfl
    rw [digit_eq, hsN, hT, hBB, set_prefix _ D os _ _ hd0 (by
      have : os.length = (sint.Z out.len).toNat := Hlen.1
      omega)]
    iframe
    iexists (k + W64 1), k, jw', (bw' - b), _
    iframe
    rw [hk1, show (sint.Z k + 1).toNat = (sint.Z k).toNat + 1 by omega]
    iframe
    ipureintro
    have h64 : (bw' - b).toNat < 64 := by omega
    have hs2 : (sint.Z (bw' - b)).toNat = (bw' - b).toNat := by omega
    refine ⟨⟨by omega, by omega⟩, by omega, by omega, ?_, by omega, by omega, ?_⟩
    · rw [mask_toNat _ _ h64, hs2]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · rw [mask_toNat _ _ h64, hs2, hsN, hT, hJ, hBB, hdrop]
  have hk : (sint.Z k).toNat = os.length := by
    have : sint.Z k = sint.Z out.len := by omega
    rw [Hlen.1, sint.nat, this]
  rw [hk, List.drop_length, List.append_nil, List.take_of_length_le (by rw [base2b_length])]
  iapply HΦ
  iframe
end
end ShrincsGo
end Perennial
