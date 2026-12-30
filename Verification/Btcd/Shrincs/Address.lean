import Shrincs.Code

/-!
  # Address encoders

  `newAddress` lays out the 22-byte SHRINCS address: the height byte, the
  eight-byte big-endian index, the type byte and three four-byte big-endian
  words. Each constructor (`wotsTWHashAddr`, ..., `fxmssTreeAddr`) calls it
  with its address type and its payload in the words. This module proves
  that each returns the bytes of `BtcLean.Shrincs.Address.toBytes` of the
  matching `Address`, for every Go input; the only premises are the code
  assumptions `ShrincsCode`.

  Checked claims:
  * `wpNewAddress`: `newAddress(h, i, t, w1, w2, w3)` returns
    `Address.pack` of the six numbers.
  * `wpWotsTWHashAddr`, `wpWotsTWPRFAddr`, `wpWotsTWPKAddr`, `wpXmssTreeAddr`,
    `wpForsTreeAddr`, `wpForsRootsAddr`, `wpForsPRFAddr`, `wpWotsCHashAddr`,
    `wpWotsCPRFAddr`, `wpWotsCPKAddr`, `wpWotsCGrindAddr`, `wpFxmssTreeAddr`:
    each constructor returns `Address.toBytes` of the matching `Address`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open BtcLean.Shrincs
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- For an unbalanced tree, the first word `wotsCPRFAddr` builds,
`uint32(shape) << 24 | uint32(depth) << 16` with shape 0, is `0 * 2 ^ 24 + depth * 2 ^ 16`. -/
theorem word1_unbalanced (d : w8) :
    (zero_val w32 ||| W32 (uint.Z d) <<< W64 16).toNat = 0 * 2 ^ 24 + d.toNat * 2 ^ 16 := by
  simp only [W32, W64, uint.Z, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.shiftLeft_eq',
    BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int, Int.reduceMod, Int.reduceToNat]
  have hd := d.isLt
  change (0#32 ||| _).toNat = _
  rw [BitVec.zero_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d.toNat * 2 ^ 16
        < 2 ^ 32)]
  omega

/-- For a balanced tree, the first word `wotsCPRFAddr` builds,
`uint32(shape) << 24 | uint32(depth) << 16` with shape 1, is `1 * 2 ^ 24 + depth * 2 ^ 16`. -/
theorem word1_balanced (d : w8) :
    (W32 16777216 ||| W32 (uint.Z d) <<< W64 16).toNat = 1 * 2 ^ 24 + d.toNat * 2 ^ 16 := by
  simp only [W32, W64, uint.Z, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.shiftLeft_eq',
    BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int, Int.reduceMod, Int.reduceToNat]
  have hd := d.isLt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d.toNat * 2 ^ 16
        < 2 ^ 32)]
  have h24 : (BitVec.ofInt 32 16777216).toNat = 2 ^ 24 * 1 := by decide
  rw [h24, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `newAddress(h, i, t, w1, w2, w3)` returns the 22 bytes
`Address.pack h i t w1 w2 w3`: the height byte, the big-endian index, the
type byte and the three big-endian words. -/
theorem wpNewAddress (K : ShrincsCode) (h : w8) (i : w64) (t : w8) (w1 w2 w3 : w32) :
    {{ (True : IProp GF) }}
      (App (App (App (App (App (App (Val (@! newAddress)) (Val #h)) (Val #i)) (Val #t))
        (Val #w1)) (Val #w2)) (Val #w3))
    {{ RET #(array.mk 22 (ofU8 (Address.pack h.toNat i.toNat t.toNat w1.toNat w2.toNat
        w3.toNat)) : GoArray w8 22); True }} := by
  have := K.address_type; have := K.bigEndian_type; have := K.newAddress_unfold
  wp_start
  ihave #Hle := bigEndian_global (zero_val _) K.bigEndian_nonnull
  wp_auto
  icases array_acc (V := w8) _ (sint.Z (W64 0)) _ _ _ (W8 0) (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; rfl) $$ a with ⟨He, a⟩
  wp_auto
  ihave a := a $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat]
  have hz : (zero_val (GoArray w8 22)).arr.set 0 h =
      [h, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0,
        W8 0, W8 0, W8 0, W8 0, W8 0, W8 0] := by
    rfl
  rw [hz]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hi⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7,
      ofU8 (toBytesBE 8 i.toNat) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    have := ofU8_toBytesBE_length 8 i.toNat
    match ofU8 (toBytesBE 8 i.toNat), this with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  wp_method_call
  wp_auto
  have hp := wpPutUint64At (GF := GF) (zero_val _) a_ptr 22 1
    [h, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0,
      W8 0, W8 0, W8 0, W8 0, W8 0, W8 0] i (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd, hi, List.take, List.drop,
      List.cons_append,
    List.nil_append] at hp
  try simp (disch := decide) only [TxscriptHash.sint_W64_lit]
  wp_apply hp $$ [a] with a
  · iexact a
  icases array_acc (V := w8) _ (sint.Z (W64 9)) _ _ _ (W8 0) (by decide)
    (by simp (disch := decide) only [TxscriptHash.sint_W64_lit]; rfl) $$ a with ⟨He, a⟩
  wp_auto
  ihave a := a $$ %_ He
  simp (disch := decide) only [TxscriptHash.sint_W64_lit, Int.reduceToNat, List.set_cons_zero,
    List.set_cons_succ]
  obtain ⟨c0, c1, c2, c3, hw1⟩ : ∃ c0 c1 c2 c3,
      ofU8 (toBytesBE 4 w1.toNat) = [c0, c1, c2, c3] := by
    have := ofU8_toBytesBE_length 4 w1.toNat
    match ofU8 (toBytesBE 4 w1.toNat), this with
    | [c0, c1, c2, c3], _ => exact ⟨c0, c1, c2, c3, rfl⟩
  obtain ⟨d0, d1, d2, d3, hw2⟩ : ∃ d0 d1 d2 d3,
      ofU8 (toBytesBE 4 w2.toNat) = [d0, d1, d2, d3] := by
    have := ofU8_toBytesBE_length 4 w2.toNat
    match ofU8 (toBytesBE 4 w2.toNat), this with
    | [d0, d1, d2, d3], _ => exact ⟨d0, d1, d2, d3, rfl⟩
  obtain ⟨e0, e1, e2, e3, hw3⟩ : ∃ e0 e1 e2 e3,
      ofU8 (toBytesBE 4 w3.toNat) = [e0, e1, e2, e3] := by
    have := ofU8_toBytesBE_length 4 w3.toNat
    match ofU8 (toBytesBE 4 w3.toNat), this with
    | [e0, e1, e2, e3], _ => exact ⟨e0, e1, e2, e3, rfl⟩
  wp_method_call
  wp_auto
  have hp := wpPutUint32At (GF := GF) (zero_val _) a_ptr 22 10
    [h, b0, b1, b2, b3, b4, b5, b6, b7, t, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0,
        W8 0, W8 0, W8 0] w1 (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.reduceAdd, hw1, List.take, List.drop, List.cons_append,
    List.nil_append] at hp
  try simp (disch := decide) only [TxscriptHash.sint_W64_lit]
  wp_apply hp $$ [a] with a
  · iexact a
  wp_method_call
  wp_auto
  have hp := wpPutUint32At (GF := GF) (zero_val _) a_ptr 22 14
    [h, b0, b1, b2, b3, b4, b5, b6, b7, t, c0, c1, c2, c3, W8 0, W8 0, W8 0, W8 0, W8 0, W8 0, W8
        0, W8 0] w2 (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.reduceAdd, hw2, List.take, List.drop, List.cons_append,
    List.nil_append] at hp
  try simp (disch := decide) only [TxscriptHash.sint_W64_lit]
  wp_apply hp $$ [a] with a
  · iexact a
  wp_method_call
  wp_auto
  have hp := wpPutUint32At (GF := GF) (zero_val _) a_ptr 22 18
    [h, b0, b1, b2, b3, b4, b5, b6, b7, t, c0, c1, c2, c3, d0, d1, d2, d3, W8 0, W8 0, W8 0, W8
        0] w3 (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.reduceAdd, hw3, List.take, List.drop, List.cons_append,
    List.nil_append] at hp
  try simp (disch := decide) only [TxscriptHash.sint_W64_lit]
  wp_apply hp $$ [a] with a
  · iexact a
  have hpk : ofU8 (Address.pack h.toNat i.toNat t.toNat w1.toNat w2.toNat w3.toNat) =
      [h, b0, b1, b2, b3, b4, b5, b6, b7, t, c0, c1, c2, c3, d0, d1, d2, d3, e0, e1, e2, e3] := by
    have hm : ∀ x y : List UInt8, ofU8 (x ++ y) = ofU8 x ++ ofU8 y :=
      fun _ _ => List.map_append ..
    simp only [Address.pack, hm, be8, hi, hw1, hw2, hw3, List.cons_append,
      List.nil_append]
  rw [hpk]
  iapply HΦ $$ %trivial

/-- `wotsTWHashAddr(layer, tree, keypair, chain, step)` returns the bytes of the
WOTS-TW chain-hash address `Address.wotsTwHash`. -/
theorem wpWotsTWHashAddr (K : ShrincsCode) (l : w8) (tr : w64) (kp : w32) (ch : w32) (st : w32) :
    {{ (True : IProp GF) }}
      (App (App (App (App (App (Val (@! wotsTWHashAddr)) (Val #l)) (Val #tr)) (Val #kp)) (Val
          #ch)) (Val #st))
    {{ RET #(array.mk 22 (ofU8 (Address.wotsTwHash l.toNat tr.toNat kp.toNat ch.toNat
        st.toNat).toBytes) : GoArray w8 22); True }} := by
  have := K.address_type; have := K.wotsTWHashAddr_unfold
  wp_start
  wp_auto
  wp_apply wpNewAddress K
  simp only [Address.toBytes, slWotsTwHash]
  iapply HΦ $$ %trivial

/-- `wotsTWPRFAddr(layer, tree, keypair, chain)` returns the bytes of the WOTS-TW
secret-derivation address `Address.wotsTwPrf`. -/
theorem wpWotsTWPRFAddr (K : ShrincsCode) (l : w8) (tr : w64) (kp : w32) (ch : w32) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! wotsTWPRFAddr)) (Val #l)) (Val #tr)) (Val #kp)) (Val #ch))
    {{ RET #(array.mk 22 (ofU8 (Address.wotsTwPrf l.toNat tr.toNat kp.toNat ch.toNat).toBytes) :
        GoArray w8 22); True }} := by
  have := K.address_type; have := K.wotsTWPRFAddr_unfold
  wp_start
  wp_auto
  wp_apply wpNewAddress K
  simp only [Address.toBytes, slWotsTwPrf]
  iapply HΦ $$ %trivial

/-- `wotsTWPKAddr(layer, tree, keypair)` returns the bytes of the WOTS-TW
public-key compression address `Address.wotsTwPk`. -/
theorem wpWotsTWPKAddr (K : ShrincsCode) (l : w8) (tr : w64) (kp : w32) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! wotsTWPKAddr)) (Val #l)) (Val #tr)) (Val #kp))
    {{ RET #(array.mk 22 (ofU8 (Address.wotsTwPk l.toNat tr.toNat kp.toNat).toBytes) : GoArray w8
        22); True }} := by
  have := K.address_type; have := K.wotsTWPKAddr_unfold
  wp_start
  wp_auto
  wp_apply wpNewAddress K
  simp only [Address.toBytes, slWotsTwPk]
  iapply HΦ $$ %trivial

/-- `xmssTreeAddr(layer, tree, height, index)` returns the bytes of the XMSS
tree-node address `Address.xmssTree`. -/
theorem wpXmssTreeAddr (K : ShrincsCode) (l : w8) (tr : w64) (ht : w32) (ix : w32) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! xmssTreeAddr)) (Val #l)) (Val #tr)) (Val #ht)) (Val #ix))
    {{ RET #(array.mk 22 (ofU8 (Address.xmssTree l.toNat tr.toNat ht.toNat ix.toNat).toBytes) :
        GoArray w8 22); True }} := by
  have := K.address_type; have := K.xmssTreeAddr_unfold
  wp_start
  wp_auto
  wp_apply wpNewAddress K
  simp only [Address.toBytes, slXmssTree]
  iapply HΦ $$ %trivial

/-- `forsTreeAddr(layer, tree, keypair, height, index)` returns the bytes of the
FORS tree-node address `Address.forsTree`. -/
theorem wpForsTreeAddr (K : ShrincsCode) (l : w8) (tr : w64) (kp : w32) (ht : w32) (ix : w32) :
    {{ (True : IProp GF) }}
      (App (App (App (App (App (Val (@! forsTreeAddr)) (Val #l)) (Val #tr)) (Val #kp)) (Val #ht))
          (Val #ix))
    {{ RET #(array.mk 22 (ofU8 (Address.forsTree l.toNat tr.toNat kp.toNat ht.toNat
        ix.toNat).toBytes) : GoArray w8 22); True }} := by
  have := K.address_type; have := K.forsTreeAddr_unfold
  wp_start
  wp_auto
  wp_apply wpNewAddress K
  simp only [Address.toBytes, slForsTree]
  iapply HΦ $$ %trivial

/-- `forsRootsAddr(layer, tree, keypair)` returns the bytes of the FORS
roots-compression address `Address.forsRoots`. -/
theorem wpForsRootsAddr (K : ShrincsCode) (l : w8) (tr : w64) (kp : w32) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! forsRootsAddr)) (Val #l)) (Val #tr)) (Val #kp))
    {{ RET #(array.mk 22 (ofU8 (Address.forsRoots l.toNat tr.toNat kp.toNat).toBytes) : GoArray w8
        22); True }} := by
  have := K.address_type; have := K.forsRootsAddr_unfold
  wp_start
  wp_auto
  wp_apply wpNewAddress K
  simp only [Address.toBytes, slForsRoots]
  iapply HΦ $$ %trivial

/-- `forsPRFAddr(layer, tree, keypair, index)` returns the bytes of the FORS
secret-derivation address `Address.forsPrf`. -/
theorem wpForsPRFAddr (K : ShrincsCode) (l : w8) (tr : w64) (kp : w32) (ix : w32) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! forsPRFAddr)) (Val #l)) (Val #tr)) (Val #kp)) (Val #ix))
    {{ RET #(array.mk 22 (ofU8 (Address.forsPrf l.toNat tr.toNat kp.toNat ix.toNat).toBytes) :
        GoArray w8 22); True }} := by
  have := K.address_type; have := K.forsPRFAddr_unfold
  wp_start
  wp_auto
  wp_apply wpNewAddress K
  simp only [Address.toBytes, slForsPrf]
  iapply HΦ $$ %trivial

/-- `wotsCHashAddr(height, index, chain, step)` returns the bytes of the WOTS+C
chain-hash address `Address.wotsCHash`. -/
theorem wpWotsCHashAddr (K : ShrincsCode) (h : w8) (i : w64) (ch : w32) (st : w32) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! wotsCHashAddr)) (Val #h)) (Val #i)) (Val #ch)) (Val #st))
    {{ RET #(array.mk 22 (ofU8 (Address.wotsCHash h.toNat i.toNat ch.toNat st.toNat).toBytes) :
        GoArray w8 22); True }} := by
  have := K.address_type; have := K.wotsCHashAddr_unfold
  wp_start
  wp_auto
  wp_apply wpNewAddress K
  simp only [Address.toBytes, sfWotsCHash]
  iapply HΦ $$ %trivial

/-- `wotsCPKAddr(height, index)` returns the bytes of the WOTS+C public-key
compression address `Address.wotsCPk`. -/
theorem wpWotsCPKAddr (K : ShrincsCode) (h : w8) (i : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! wotsCPKAddr)) (Val #h)) (Val #i))
    {{ RET #(array.mk 22 (ofU8 (Address.wotsCPk h.toNat i.toNat).toBytes) : GoArray w8 22); True
        }} := by
  have := K.address_type; have := K.wotsCPKAddr_unfold
  wp_start
  wp_auto
  wp_apply wpNewAddress K
  simp only [Address.toBytes, sfWotsCPk]
  iapply HΦ $$ %trivial

/-- `wotsCGrindAddr(height, index)` returns the bytes of the WOTS+C grinding
address `Address.wotsCGrind`. -/
theorem wpWotsCGrindAddr (K : ShrincsCode) (h : w8) (i : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! wotsCGrindAddr)) (Val #h)) (Val #i))
    {{ RET #(array.mk 22 (ofU8 (Address.wotsCGrind h.toNat i.toNat).toBytes) : GoArray w8 22);
        True }} := by
  have := K.address_type; have := K.wotsCGrindAddr_unfold
  wp_start
  wp_auto
  wp_apply wpNewAddress K
  simp only [Address.toBytes, sfWotsCGrind]
  iapply HΦ $$ %trivial

/-- `fxmssTreeAddr(height, index)` returns the bytes of the FXMSS tree-node
address `Address.fxmssTree`. -/
theorem wpFxmssTreeAddr (K : ShrincsCode) (h : w8) (i : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! fxmssTreeAddr)) (Val #h)) (Val #i))
    {{ RET #(array.mk 22 (ofU8 (Address.fxmssTree h.toNat i.toNat).toBytes) : GoArray w8 22); True
        }} := by
  have := K.address_type; have := K.fxmssTreeAddr_unfold
  wp_start
  wp_auto
  wp_apply wpNewAddress K
  simp only [Address.toBytes, sfFxmssTree]
  iapply HΦ $$ %trivial

/-- `wotsCPRFAddr(height, index, Structure{shape, depth}, chain)`, for the
unbalanced shape 0 or the balanced shape 1, returns the bytes of the WOTS+C
secret-derivation address `Address.wotsCPrf`, whose first word carries the
shape at bits 24 to 31 and the depth byte at bits 16 to 23. -/
theorem wpWotsCPRFAddr (K : ShrincsCode) (h : w8) (i : w64) (b : Bool) (d : w8) (ch : w32) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! wotsCPRFAddr)) (Val #h)) (Val #i))
        (Val #(Structure.mk (if b then W8 1 else W8 0) d))) (Val #ch))
    {{ RET #(array.mk 22 (ofU8 (Address.wotsCPrf h.toNat i.toNat b d.toNat ch.toNat).toBytes) :
        GoArray w8 22); True }} := by
  have := K.address_type; have := K.wotsCPRFAddr_unfold; have := K.structure_type
  have := K.shape_type
  wp_start
  wp_auto
  have e0 : (W32 (uint.Z (W8 0)) <<< W64 24 : w32) = zero_val w32 := by decide
  have e1 : (W32 (uint.Z (W8 1)) <<< W64 24 : w32) = W32 16777216 := by decide
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, e0, e1] <;>
    wp_apply wpNewAddress K <;>
    simp only [Address.toBytes, sfWotsCPrf, word1_unbalanced, word1_balanced, Bool.false_eq_true,
      ite_true, ite_false] <;>
    iapply HΦ $$ %trivial

end
end ShrincsGo
end Perennial
