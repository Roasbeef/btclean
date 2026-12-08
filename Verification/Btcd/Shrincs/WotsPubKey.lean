import Shrincs.WotsChain
import Shrincs.WotsCMap
import Shrincs.GoSemantics

/-!
  # WOTS public keys from signatures

  `wotsTWPubKeyFromSig` and `wotsCPubKeyFromSig` read each chain's start
  node out of the signature, run the chain to its tip, lay the tips out in
  a byte array and compress them with `tweak`. This module proves they
  return the spec's `wotsTwPubkeyFromSig` and `wotsCPubkeyFromSig`.

  Reading a node out of the signature is Go's slice-to-array conversion
  `node(sig[a:b])`, with `uint32` bounds. The pinned Perennial semantics
  gives neither step, so the triples take two hypotheses:
  `SliceToNodeContract` here (converting a 16-element byte slice to `node`
  returns the array of its bytes and leaves the slice as it was, Go's rule
  when the lengths match) and `SliceU32Semantics` from `GoSemantics.lean`.
  Both are consistent with `go.Semantics`: `SemanticsConsistent.lean` proves
  `SliceToNodeContract` from Go's conversion step in a model of
  `go.Semantics` built from any model of `go.Semantics` and the code
  assumptions with an idempotent underlying-type function, where
  `SliceU32Semantics` also holds.

  Checked claims:
  - `wpWotsTWCompress`, `wpWotsCCompress`: compressing the tips is the
    spec's `T_sl` and `T_sf`.
  - `wpWotsTWPubKeyFromSig`: for a 560-byte signature, the recovered key is
    `wotsTwPubkeyFromSig`.
  - `wpWotsCPubKeyFromSig`: for a 514-byte signature, Go's `(pk, ok)` is
    `(pk, true)` when the spec's `wotsCPubkeyFromSig` is `some pk`, and
    `(node{}, false)` when it is `none`.
  - `wotsCPubkeyFromSig_eq`: the spec's recovery unfolded over the
    counter's digits, as the Go code computes it.
  - `be16_toNat`, `wotsC_counter`: Go's `uint16(sig[0])<<8 | uint16(sig[1])`
    is the spec's big-endian counter.
  - `tips_step`, `subslice_ofU8`, `uint_mul16` and the other index lemmas:
    the buffer and index arithmetic the loops use.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The tip of WOTS-TW chain `i` when recovering a key from signature `s`
for message `m`: the chain run from the signature's `i`th node and the
message's `i`th index up to step 15. -/
def wotsTwTip (s m pkSeed : List UInt8) (layer tree keypair i : Nat) : List UInt8 :=
  BtcLean.Shrincs.wotsTwChainIter (BtcLean.Shrincs.slice s (i * 16) ((i + 1) * 16))
    ((BtcLean.Shrincs.wotsTwMessageToIndexes m).getD i 0) 15 pkSeed layer tree keypair i

/-- An `int` built from a natural number below `2 ^ 63` has that value. -/
theorem sint_W64_nat (k : Nat) (h : k < 2 ^ 63) : sint.Z (W64 (k : Int)) = k := by
  simp only [sint.Z, W64, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega

/-- The `int` index of a natural number below `2 ^ 63` is that number. -/
theorem sint_nat_W64_nat (k : Nat) (h : k < 2 ^ 63) : sint.nat (W64 (k : Int)) = k := by
  simp only [sint.nat, sint_W64_nat k h]; omega

/-- The `uint32` product `r * 16` has value `16 * r` when `r` is below `2 ^ 28`. -/
theorem uint_mul16 (r : w32) (h : r.toNat < 2 ^ 28) :
    uint.Z (r * W32 16) = ((16 * r.toNat : Nat) : Int) := by
  simp only [uint.Z, BitVec.toNat_mul, show (W32 16 : w32).toNat = 16 from rfl]
  rw [Nat.mod_eq_of_lt (by omega)]; push_cast; ring

/-- The `uint32` product `(r + 1) * 16` has value `16 * r + 16` when `r` is
below `2 ^ 27`. -/
theorem uint_succ_mul16 (r : w32) (h : r.toNat < 2 ^ 27) :
    uint.Z ((r + W32 1) * W32 16) = ((16 * r.toNat + 16 : Nat) : Int) := by
  simp only [uint.Z, BitVec.toNat_mul, BitVec.toNat_add, show (W32 16 : w32).toNat = 16 from rfl,
    show (W32 1 : w32).toNat = 1 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : r.toNat + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
  push_cast; ring

/-- The `uint32` sum `2 + r * 16` has value `2 + 16 * r` when `r` is below
`2 ^ 27`. -/
theorem uint_two_add_mul16 (r : w32) (h : r.toNat < 2 ^ 27) :
    uint.Z (W32 2 + r * W32 16) = ((2 + 16 * r.toNat : Nat) : Int) := by
  simp only [uint.Z, BitVec.toNat_add, BitVec.toNat_mul, show (W32 16 : w32).toNat = 16 from rfl,
    show (W32 2 : w32).toNat = 2 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : r.toNat * 16 < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
  push_cast; ring

/-- The `uint32` sum `2 + (r + 1) * 16` has value `2 + 16 * r + 16` when `r`
is below `2 ^ 27`. -/
theorem uint_two_add_succ_mul16 (r : w32) (h : r.toNat < 2 ^ 27) :
    uint.Z (W32 2 + (r + W32 1) * W32 16) = ((2 + 16 * r.toNat + 16 : Nat) : Int) := by
  simp only [uint.Z, BitVec.toNat_add, BitVec.toNat_mul, show (W32 16 : w32).toNat = 16 from rfl,
    show (W32 2 : w32).toNat = 2 from rfl, show (W32 1 : w32).toNat = 1 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : r.toNat + 1 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : (r.toNat + 1) * 16 < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
  push_cast; ring

/-- Go's `bs[a:b]` of the bytes of `s` is the bytes of the spec's
`slice s a b`. -/
theorem subslice_ofU8 (s : List UInt8) (a b : Nat) :
    subslice a b (ofU8 s) = ofU8 (BtcLean.Shrincs.slice s a b) := by
  simp only [subslice, ofU8, BtcLean.Shrincs.slice, List.map_drop, List.map_take]
  rw [List.drop_take]

/-- In an `n`-byte buffer that holds the `r` 16-byte tips `P` followed by
zeros, replacing the 16 bytes at offset `16 * r` with `x`, when they fit,
gives the tips `P ++ [x]` followed by zeros. -/
theorem tips_step (n : Nat) (P : List (List UInt8)) (hP : ∀ p ∈ P, p.length = 16)
    (x : List UInt8) (r : Nat) (hr : 16 * r + 16 ≤ n) (hPr : P.length = r) :
    (ofU8 (BtcLean.Shrincs.concat P) ++ List.replicate (n - 16 * r) (W8 0)).take (16 * r) ++
        ofU8 x ++
        (ofU8 (BtcLean.Shrincs.concat P) ++ List.replicate (n - 16 * r) (W8 0)).drop
          (16 * r + 16) =
      ofU8 (BtcLean.Shrincs.concat (P ++ [x])) ++
        List.replicate (n - 16 * (r + 1)) (W8 0) := by
  have hlen : (ofU8 (BtcLean.Shrincs.concat P)).length = 16 * r := by
    simp only [ofU8, List.length_map, BtcLean.Shrincs.concat_length_of_forall hP, hPr]
    ring
  set A := ofU8 (BtcLean.Shrincs.concat P) with hA
  have h1 : (A ++ List.replicate (n - 16 * r) (W8 0)).take (16 * r) = A := by
    rw [← hlen, List.take_left]
  have h2 : (A ++ List.replicate (n - 16 * r) (W8 0)).drop (16 * r + 16) =
      List.replicate (n - 16 * (r + 1)) (W8 0) := by
    rw [show 16 * r + 16 = A.length + 16 by omega, List.drop_append, List.drop_replicate,
      List.drop_of_length_le (by omega), List.nil_append]
    congr 1
    omega
  rw [h1, h2, hA]
  simp only [BtcLean.Shrincs.concat, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, ofU8, List.map_append]

/-- WOTS-TW produces 35 chain indexes. -/
theorem wotsTwMessageToIndexes_length (m : List UInt8) :
    (BtcLean.Shrincs.wotsTwMessageToIndexes m).length = 35 := by
  simp only [BtcLean.Shrincs.wotsTwMessageToIndexes, List.length_append, List.length_map,
    List.length_range, BtcLean.Shrincs.base2b_length]
  decide

/-- Go's `uint16(a)<<8 | uint16(b)` is the big-endian value `a * 256 + b`. -/
theorem be16_toNat (a b : w8) :
    (W16 (uint.Z a) <<< W64 8 ||| W16 (uint.Z b)).toNat = a.toNat * 256 + b.toNat := by
  simp only [W16, W64, uint.Z, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.shiftLeft_eq',
    BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int, Int.reduceMod, Int.reduceToNat]
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 16),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 16),
    Nat.mod_eq_of_lt (by omega : a.toNat * 2 ^ 8 < 2 ^ 16),
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : b.toNat < 2 ^ 8)]
  omega

/-- The spec's WOTS+C counter, the big-endian value of a signature's first
two bytes, is `s[0] * 256 + s[1]`. -/
theorem wotsC_counter (s : List UInt8) (h : 2 ≤ s.length) :
    BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice s 0 2) =
      s[0].toNat * 256 + s[1].toNat := by
  match s, h with
  | a :: b :: _, _ => simp [BtcLean.Shrincs.slice, BtcLean.Shrincs.fromBytesBE]

/-- The tip of WOTS+C chain `i` when recovering a key from signature `s`
with digits `D`: the chain run from the signature's `i`th node, after the
two counter bytes, and the `i`th digit up to step 15. -/
def wotsCTip (s : List UInt8) (D : List Nat) (pkSeed : List UInt8) (height index i : Nat) :
    List UInt8 :=
  BtcLean.Shrincs.wotsCChainIter (BtcLean.Shrincs.slice s (2 + i * 16) (2 + (i + 1) * 16))
    (D.getD i 0) 15 pkSeed height index i

/-- The spec's `wotsCPubkeyFromSig` is `T_sf` of the 32 chain tips when the
counter's digits sum to 240, and `none` otherwise. -/
theorem wotsCPubkeyFromSig_eq (s dg pkSeed : List UInt8) (height index : Nat) :
    BtcLean.Shrincs.wotsCPubkeyFromSig s dg pkSeed height index =
      let D := wotsCDigits pkSeed dg height index
        (BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice s 0 2))
      if D.sum = 240 then
        some (BtcLean.Shrincs.tSf pkSeed (.wotsCPk height index)
          (BtcLean.Shrincs.concat ((List.range 32).map
            (fun i => wotsCTip s D pkSeed height index i))))
      else none := by
  have h1 : BtcLean.Shrincs.wotsCChainCount = 32 := by decide
  have h2 : 2 ^ BtcLean.Shrincs.wotsCChainBits - 1 = 15 := by decide
  simp only [BtcLean.Shrincs.wotsCPubkeyFromSig, wotsCMapDigest_eq, h1, h2, wotsCTip]
  split_ifs <;> rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Go's slice-to-array conversion `node(s)`.** Converting a byte slice of
exactly 16 elements `bs` to `node` returns the 16-byte array of `bs` and
leaves the slice as it was. -/
def SliceToNodeContract : Prop :=
  ∀ (s : GoSlice) (bs : List w8) (dq : DFrac), bs.length = 16 →
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte) node.ty))) (Val #s))
    {{ RET #(array.mk 16 bs : GoArray w8 16); s ↦*{dq} bs }}

/-- **`wotsTWCompress` is `T_sl`.** On a hasher keyed to `pkSeed`,
`t.wotsTWCompress(&tips, layer, tree, keypair)` for a 560-byte array `tips`
holding `tb` returns `tSl pkSeed (wotsTwPk layer tree keypair) tb`, and gives
the hasher and the array back. -/
theorem wpWotsTWCompress (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (tips : Loc) (tb : List UInt8) (layer : w8) (tree : w64) (keypair : w32)
    (htb : tb.length = 560) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        tips ↦ (array.mk 560 (ofU8 tb) : GoArray w8 560) : IProp GF) }}
      (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsTWCompress"))
        (Val #tips)) (Val #layer)) (Val #tree)) (Val #keypair))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.tSl pkSeed
          (.wotsTwPk layer.toNat tree.toNat keypair.toNat) tb)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        tips ↦ (array.mk 560 (ofU8 tb) : GoArray w8 560) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr, Ht⟩ HΦ
  simp only [BtcLean.Shrincs.tSl]
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpWotsTWPKAddr K layer tree keypair
  have wt := array_window (V := w8) (GF := GF) tips 560 0 560 (ofU8 tb)
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wt
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wt $$ Ht with ⟨Hs, Hw⟩
  have hto : (ofU8 tb).length = 560 := by simp [ofU8, htb]
  rw [List.take_of_length_le (by omega : (ofU8 tb).length ≤ 560)]
  wp_apply wpTweakRep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) _ tb (DFrac.own 1)
    (by omega) $$ [Hr adrs Hs] as ⟨Hr, Ha, Hs⟩
  · iframe
  ihave Ht := Hw $$ %_ %hto Hs
  rw [List.drop_of_length_le (by omega : (ofU8 tb).length ≤ 560), List.append_nil]
  iapply HΦ
  iframe

/-- **`wotsCCompress` is `T_sf`.** On a hasher keyed to `pkSeed`,
`t.wotsCCompress(tips, height, index)` for a byte slice holding `tb`, of at
most 560 bytes, returns `tSf pkSeed (wotsCPk height index) tb`, and gives the
hasher and the slice back. -/
theorem wpWotsCCompress (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (tips : GoSlice) (tb : List UInt8) (dq : DFrac) (height : w8) (index : w64)
    (htb : tb.length ≤ 560) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ tips ↦*{dq} ofU8 tb : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCCompress"))
        (Val #tips)) (Val #height)) (Val #index))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.tSf pkSeed
          (.wotsCPk height.toNat index.toNat) tb)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗ tips ↦*{dq} ofU8 tb }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr, Ht⟩ HΦ
  simp only [BtcLean.Shrincs.tSf]
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpWotsCPKAddr K height index
  wp_apply wpTweakRep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) _ tb dq htb
    $$ [Hr adrs Ht] as ⟨Hr, Ha, Ht⟩
  · iframe
  iapply HΦ
  iframe

/-- **`wotsTWPubKeyFromSig` is the spec's WOTS-TW key recovery.** On a
hasher keyed to `pkSeed`, `t.wotsTWPubKeyFromSig(sig, &msg, layer, tree,
keypair)` for a 560-byte signature slice holding `s` and a 16-byte message
`m` returns `wotsTwPubkeyFromSig s m pkSeed layer tree keypair`, and gives
the hasher, the signature and the message back. -/
theorem wpWotsTWPubKeyFromSig (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics)
    (HC : SliceToNodeContract (GF := GF)) (t : Loc) (pkSeed : List UInt8)
    (sig : GoSlice) (s : List UInt8) (ds : DFrac) (msg : Loc) (m : List UInt8) (dm : DFrac)
    (layer : w8) (tree : w64) (keypair : w32) (hs : s.length = 560) (hm : m.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsTWPubKeyFromSig"))
        (Val #sig)) (Val #msg)) (Val #layer)) (Val #tree)) (Val #keypair))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.wotsTwPubkeyFromSig s m pkSeed
          layer.toNat tree.toNat keypair.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := HS.low; have := HS.high; have := HS.lowArray
  iintro %Φ ⟨#Hpkg, Hr, Hs, Hm⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpWotsTWIndexes K msg (ofU8 m) dm (by simp [ofU8, hm]) $$ [Hm] as Hm
  · iframe
  rw [TxscriptCrypto.toU8_ofU8]
  set tip := fun i => wotsTwTip s m pkSeed layer.toNat tree.toNat keypair.toNat i with htip
  ihave IH : iprop(∃ (r iv : w32),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "i" ∷ i_ptr ↦ iv ∗
      "tips" ∷ tips_ptr ↦ (array.mk 560 (ofU8 (BtcLean.Shrincs.concat
          ((List.range r.toNat).map tip)) ++ List.replicate (560 - 16 * r.toNat) (W8 0)) :
          GoArray w8 560) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "%Hr" ∷ ⌜r.toNat ≤ 35⌝) $$ [«$range_i» i tips Hr]
  · iexists _, _
    iframe
    rw [show (zero_val w32 : w32).toNat = 0 from rfl]
    simp only [List.range_zero, List.map_nil, BtcLean.Shrincs.concat, List.flatten_nil, ofU8,
      Nat.mul_zero, Nat.sub_zero, List.nil_append]
    iframe
    ipureintro; omega
  ihave %Hsl := ownSlice_len $$ Hs
  ihave %Hsw := ownSlice_wf $$ Hs
  have hslen : (ofU8 s).length = 560 := by simp [ofU8, hs]
  have hcap : 560 ≤ sint.Z sig.cap := by
    have h1 : 560 = (sint.Z sig.len).toNat := hslen ▸ Hsl.1
    omega
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W32 35)
  · have hr : r.toNat < 35 := by simpa [uint.Z] using hlt
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    rw [uint_mul16 r (by omega), uint_succ_mul16 r (by omega)]
    have hlo := sint_W64_nat (16 * r.toNat) (by omega)
    have hhi := sint_W64_nat (16 * r.toNat + 16) (by omega)
    have hb : 0 ≤ sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ∧
        sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ≤ sint.Z (W64 ((16 * r.toNat + 16 : Nat) : Int)) ∧
        sint.Z (W64 ((16 * r.toNat + 16 : Nat) : Int)) ≤ sint.Z sig.cap := by
      rw [hlo, hhi]; omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 ((16 * r.toNat : Nat) : Int))
      (W64 ((16 * r.toNat + 16 : Nat) : Int)) sig ds (ofU8 s)
      ⟨by omega, by omega, by have h1 : 560 = (sint.Z sig.len).toNat := hslen ▸ Hsl.1; omega⟩
    rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega), subslice_ofU8] at hsplit
    icases hsplit.1 $$ Hs with ⟨H1, H2, H3⟩
    have hnode : (BtcLean.Shrincs.slice s (16 * r.toNat) (16 * r.toNat + 16)).length = 16 := by
      simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
    wp_apply HC _ (ofU8 (BtcLean.Shrincs.slice s (16 * r.toNat) (16 * r.toNat + 16))) ds
      (by simp [ofU8, hnode]) $$ [H2] as H2
    · iframe
    have hri : sint.Z (W64 (uint.Z r)) = (r.toNat : Int) := by
      have := sint_W64_nat r.toNat (by omega); simpa [uint.Z] using this
    have hib : 0 ≤ sint.Z (W64 (uint.Z r)) ∧ sint.Z (W64 (uint.Z r)) < 35 := by
      rw [hri]; omega
    simp only [hib, _root_.and_self, ↓reduceIte]
    rw [hri]
    set I := BtcLean.Shrincs.wotsTwMessageToIndexes m with hI
    have hIlen : I.length = 35 := wotsTwMessageToIndexes_length m
    have hrI : r.toNat < I.length := by omega
    icases array_acc (V := w32) idx_ptr (r.toNat : Int) _ _ _ (BitVec.ofNat 32 I[r.toNat])
      (by omega) (by simp [List.getElem?_map, List.getElem?_eq_getElem hrI]) $$ idx with ⟨He, Hidx⟩
    wp_auto
    ihave idx := Hidx $$ %_ He
    rw [show ((r.toNat : Int)).toNat = r.toNat from rfl]
    wp_apply wpWotsTWChain marshaled H t pkSeed _ _ _ layer tree keypair r hnode $$ [Hr]
      as Hr
    · iframe
    rw [uint_mul16 r (by omega)]
    have h560 : sint.Z (W64 560) = 560 := rfl
    have hb2 : 0 ≤ sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ∧
        sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ≤ sint.Z (W64 560) ∧
        sint.Z (W64 560) ≤ 560 := by
      rw [hlo, h560]; omega
    simp only [hb2, _root_.and_self, ↓reduceIte]
    wp_auto
    have hIr : I[r.toNat] ≤ 15 := by
      have := BtcLean.Shrincs.wotsTwMessageToIndexes_getD_le m r.toNat
      rw [List.getD_eq_getElem _ _ hrI] at this
      exact this
    have htipeq : BtcLean.Shrincs.wotsTwChainIter
        (BtcLean.Shrincs.slice s (16 * r.toNat) (16 * r.toNat + 16))
        (BitVec.ofNat 32 I[r.toNat]).toNat 15 pkSeed layer.toNat tree.toNat
        keypair.toNat r.toNat = tip r.toNat := by
      rw [htip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : I[r.toNat] < 2 ^ 32)]
      unfold wotsTwTip
      dsimp only
      rw [← hI, List.getD_eq_getElem _ _ hrI, show r.toNat * 16 = 16 * r.toNat by ring,
        show (r.toNat + 1) * 16 = 16 * r.toNat + 16 by ring]
    rw [htipeq]
    have htiplen : (tip r.toNat).length = 16 := by
      rw [← htipeq]; exact BtcLean.Shrincs.wotsTwChainIter_length hnode ..
    have hPall : ∀ p ∈ (List.range r.toNat).map tip, p.length = 16 := by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, hi, rfl⟩
      rw [htip]
      exact BtcLean.Shrincs.wotsTwChainIter_length (by
        simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega) ..
    have hBlen : (ofU8 (BtcLean.Shrincs.concat ((List.range r.toNat).map tip)) ++
        List.replicate (560 - 16 * r.toNat) (W8 0)).length = 560 := by
      simp only [List.length_append, List.length_replicate, ofU8, List.length_map,
        BtcLean.Shrincs.concat_length_of_forall hPall, List.length_range]
      omega
    wp_apply wpCopyArrayInto tips_ptr 560 (16 * r.toNat) _ tip_ptr 16 (ofU8 (tip r.toNat))
      (DFrac.own 1) hBlen (by simp [ofU8, htiplen]) (by omega) (by norm_num) $$ [tips tip]
      as %n ⟨tips, tip⟩
    · iframe
    rw [tips_step 560 _ hPall _ r.toNat (by omega) (by simp)]
    have hjoin := ownSlice_slice (GF := GF) (V := w8) (W64 ((16 * r.toNat : Nat) : Int))
      (W64 ((16 * r.toNat + 16 : Nat) : Int)) sig ds (ofU8 s)
      ⟨by omega, by omega, by have h1 : 560 = (sint.Z sig.len).toNat := hslen ▸ Hsl.1; omega⟩
    rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega), subslice_ofU8] at hjoin
    ihave Hs := hjoin.2 $$ [H1 H2 H3]
    · iframe
    rw [← List.map_set, List.set_getElem_self]
    simp only [Nat.cast_ofNat]
    wp_for_post
    iframe
    iexists (r + W32 1), r
    have hr1 : (r + W32 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]; omega
    rw [hr1, List.range_succ, List.map_append, List.map_singleton]
    iframe
    ipureintro; omega
  have hr : r.toNat = 35 := by
    have : ¬ r.toNat < 35 := by simpa [uint.Z] using hlt
    omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hr, show 560 - 16 * 35 = 0 from rfl, List.replicate_zero, List.append_nil]
  have hPall : ∀ p ∈ (List.range 35).map tip, p.length = 16 := by
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    rw [htip]
    exact BtcLean.Shrincs.wotsTwChainIter_length (by
      simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega) ..
  have hTlen : (BtcLean.Shrincs.concat ((List.range 35).map tip)).length = 560 := by
    rw [BtcLean.Shrincs.concat_length_of_forall hPall]; simp
  wp_apply wpWotsTWCompress marshaled H t pkSeed tips_ptr _ layer tree keypair hTlen
    $$ [Hr tips] as ⟨Hr, tips⟩
  · iframe
  have hspec : BtcLean.Shrincs.wotsTwPubkeyFromSig s m pkSeed layer.toNat tree.toNat keypair.toNat =
      BtcLean.Shrincs.tSl pkSeed (.wotsTwPk layer.toNat tree.toNat keypair.toNat)
        (BtcLean.Shrincs.concat ((List.range 35).map tip)) := by
    rw [htip]; rfl
  rw [hspec]
  iapply HΦ
  iframe

/-- **`wotsCPubKeyFromSig` is the spec's WOTS+C key recovery.** On a hasher
keyed to `pkSeed`, `t.wotsCPubKeyFromSig(sig, &digest, height, index)` for a
514-byte signature slice holding `s` and a 32-byte digest `dg` returns
`(pk, true)` when the spec's `wotsCPubkeyFromSig s dg pkSeed height index` is
`some pk`, and `(node{}, false)` when it is `none`; it gives the hasher, the
signature and the digest back. -/
theorem wpWotsCPubKeyFromSig (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics)
    (HC : SliceToNodeContract (GF := GF)) (t : Loc) (pkSeed : List UInt8)
    (sig : GoSlice) (s : List UInt8) (ds : DFrac) (digest : Loc) (dg : List UInt8) (dd : DFrac)
    (height : w8) (index : w64) (hs : s.length = 514) (hdg : dg.length = 32) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) : IProp GF) }}
      (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCPubKeyFromSig"))
        (Val #sig)) (Val #digest)) (Val #height)) (Val #index))
    {{ RET (PairV
          #(array.mk 16 (ofU8 ((BtcLean.Shrincs.wotsCPubkeyFromSig s dg pkSeed height.toNat
            index.toNat).getD (List.replicate 16 0))) : GoArray w8 16)
          #((BtcLean.Shrincs.wotsCPubkeyFromSig s dg pkSeed height.toNat index.toNat).isSome));
        hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := HS.low; have := HS.high; have := HS.lowArray
  iintro %Φ ⟨#Hpkg, Hr, Hs, Hd⟩ HΦ
  ihave %Hsl := ownSlice_len $$ Hs
  ihave %Hsw := ownSlice_wf $$ Hs
  have hslen : (ofU8 s).length = 514 := by simp [ofU8, hs]
  have hlen514 : sint.Z sig.len = 514 := by
    have h1 : 514 = (sint.Z sig.len).toNat := hslen ▸ Hsl.1
    omega
  have h0 : sint.Z (W64 0) = 0 := rfl
  have h1 : sint.Z (W64 1) = 1 := rfl
  wp_method_call
  wp_call
  wp_auto
  simp only [h0, hlen514, show (0 : Int) ≤ 0 from le_refl _, show (0 : Int) < 514 by norm_num,
    _root_.and_self, ↓reduceIte]
  have hs0 : 0 < s.length := by omega
  have hs1 : 1 < s.length := by omega
  wp_apply wp_load_slice_index (t := go.byte) _ 0 _ _ (UInt8.toBitVec s[0]) (le_refl _)
    $$ [Hs] as Hs
  · iframe; ipureintro; simp [ofU8, List.getElem?_map, List.getElem?_eq_getElem hs0]
  simp only [h1, hlen514, show (0 : Int) ≤ 1 by norm_num, show (1 : Int) < 514 by norm_num,
    _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index (t := go.byte) _ 1 _ _ (UInt8.toBitVec s[1]) (by norm_num)
    $$ [Hs] as Hs
  · iframe; ipureintro; simp [ofU8, List.getElem?_map, List.getElem?_eq_getElem hs1]
  wp_auto
  set c : w16 := W16 (uint.Z s[0].toBitVec) <<< W64 8 ||| W16 (uint.Z s[1].toBitVec) with hc
  have hcn : c.toNat = BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice s 0 2) := by
    rw [hc, be16_toNat, wotsC_counter s (by omega)]; rfl
  wp_apply wpWotsCMapDigest marshaled H t pkSeed digest dg dd height index c hdg $$ [Hr Hd]
    as ⟨Hr, Hd⟩
  · iframe
  rw [hcn]
  rw [wotsCPubkeyFromSig_eq]
  set D := wotsCDigits pkSeed dg height.toNat index.toNat
    (BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice s 0 2)) with hD
  by_cases hsum : D.sum = 240
  swap
  · simp only [hsum, decide_false, Bool.not_false, ↓reduceIte, Option.getD_none,
      Option.isSome_none]
    wp_auto
    have hz : (array.mk 16 (ofU8 (List.replicate 16 0)) : GoArray w8 16) =
        zero_val (GoArray w8 16) := rfl
    rw [hz]
    iapply HΦ
    iframe
  simp only [hsum, decide_true, Bool.not_true, ↓reduceIte, Option.getD_some,
    Option.isSome_some]
  wp_auto
  set tip := fun i => wotsCTip s D pkSeed height.toNat index.toNat i with htip
  have hDlen : D.length = 32 := BtcLean.Shrincs.base2b_length ..
  have hDlt : ∀ d ∈ D, d < 16 := fun d hd => BtcLean.Shrincs.base2b_lt _ _ _ d hd
  have hcap : 514 ≤ sint.Z sig.cap := by omega
  ihave IH : iprop(∃ (r iv : w32),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "i" ∷ i_ptr ↦ iv ∗
      "tips" ∷ tips_ptr ↦ (array.mk 512 (ofU8 (BtcLean.Shrincs.concat
          ((List.range r.toNat).map tip)) ++ List.replicate (512 - 16 * r.toNat) (W8 0)) :
          GoArray w8 512) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "%Hr" ∷ ⌜r.toNat ≤ 32⌝) $$ [«$range_i» i tips Hr]
  · iexists _, _
    iframe
    rw [show (zero_val w32 : w32).toNat = 0 from rfl]
    simp only [List.range_zero, List.map_nil, BtcLean.Shrincs.concat, List.flatten_nil, ofU8,
      Nat.mul_zero, Nat.sub_zero, List.nil_append]
    iframe
    ipureintro; omega
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W32 32)
  · have hr : r.toNat < 32 := by simpa [uint.Z] using hlt
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    rw [uint_two_add_mul16 r (by omega), uint_two_add_succ_mul16 r (by omega)]
    have hlo := sint_W64_nat (2 + 16 * r.toNat) (by omega)
    have hhi := sint_W64_nat (2 + 16 * r.toNat + 16) (by omega)
    have hb : 0 ≤ sint.Z (W64 ((2 + 16 * r.toNat : Nat) : Int)) ∧
        sint.Z (W64 ((2 + 16 * r.toNat : Nat) : Int)) ≤
          sint.Z (W64 ((2 + 16 * r.toNat + 16 : Nat) : Int)) ∧
        sint.Z (W64 ((2 + 16 * r.toNat + 16 : Nat) : Int)) ≤ sint.Z sig.cap := by
      rw [hlo, hhi]; omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 ((2 + 16 * r.toNat : Nat) : Int))
      (W64 ((2 + 16 * r.toNat + 16 : Nat) : Int)) sig ds (ofU8 s)
      ⟨by omega, by omega, by omega⟩
    rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega), subslice_ofU8] at hsplit
    icases hsplit.1 $$ Hs with ⟨H1, H2, H3⟩
    have hnode : (BtcLean.Shrincs.slice s (2 + 16 * r.toNat) (2 + 16 * r.toNat + 16)).length =
        16 := by
      simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
    wp_apply HC _ (ofU8 (BtcLean.Shrincs.slice s (2 + 16 * r.toNat) (2 + 16 * r.toNat + 16))) ds
      (by simp [ofU8, hnode]) $$ [H2] as H2
    · iframe
    have hri : sint.Z (W64 (uint.Z r)) = (r.toNat : Int) := by
      have := sint_W64_nat r.toNat (by omega); simpa [uint.Z] using this
    have hib : 0 ≤ sint.Z (W64 (uint.Z r)) ∧ sint.Z (W64 (uint.Z r)) < 32 := by
      rw [hri]; omega
    simp only [hib, _root_.and_self, ↓reduceIte]
    rw [hri]
    have hrD : r.toNat < D.length := by omega
    icases array_acc (V := w32) idx_ptr (r.toNat : Int) _ _ _ (BitVec.ofNat 32 D[r.toNat])
      (by omega) (by simp [List.getElem?_map, List.getElem?_eq_getElem hrD]) $$ idx with
      ⟨He, Hidx⟩
    wp_auto
    ihave idx := Hidx $$ %_ He
    rw [show ((r.toNat : Int)).toNat = r.toNat from rfl]
    wp_apply wpWotsCChain marshaled H t pkSeed _ _ _ height index r hnode $$ [Hr] as Hr
    · iframe
    rw [uint_mul16 r (by omega)]
    have hlo2 := sint_W64_nat (16 * r.toNat) (by omega)
    have h512 : sint.Z (W64 512) = 512 := rfl
    have hb2 : 0 ≤ sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ∧
        sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ≤ sint.Z (W64 512) ∧
        sint.Z (W64 512) ≤ 512 := by
      rw [hlo2, h512]; omega
    simp only [hb2, _root_.and_self, ↓reduceIte]
    wp_auto
    have hDr : D[r.toNat] < 16 := hDlt _ (List.getElem_mem hrD)
    have htipeq : BtcLean.Shrincs.wotsCChainIter
        (BtcLean.Shrincs.slice s (2 + 16 * r.toNat) (2 + 16 * r.toNat + 16))
        (BitVec.ofNat 32 D[r.toNat]).toNat 15 pkSeed height.toNat index.toNat r.toNat =
        tip r.toNat := by
      rw [htip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : D[r.toNat] < 2 ^ 32)]
      unfold wotsCTip
      dsimp only
      rw [List.getD_eq_getElem _ _ hrD, show r.toNat * 16 = 16 * r.toNat by ring,
        show 2 + (r.toNat + 1) * 16 = 2 + 16 * r.toNat + 16 by ring]
    rw [htipeq]
    have htiplen : (tip r.toNat).length = 16 := by
      rw [← htipeq]; exact BtcLean.Shrincs.wotsCChainIter_length hnode ..
    have hPall : ∀ p ∈ (List.range r.toNat).map tip, p.length = 16 := by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, hi, rfl⟩
      rw [htip]
      exact BtcLean.Shrincs.wotsCChainIter_length (by
        simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega) ..
    have hBlen : (ofU8 (BtcLean.Shrincs.concat ((List.range r.toNat).map tip)) ++
        List.replicate (512 - 16 * r.toNat) (W8 0)).length = 512 := by
      simp only [List.length_append, List.length_replicate, ofU8, List.length_map,
        BtcLean.Shrincs.concat_length_of_forall hPall, List.length_range]
      omega
    wp_apply wpCopyArrayInto tips_ptr 512 (16 * r.toNat) _ tip_ptr 16 (ofU8 (tip r.toNat))
      (DFrac.own 1) hBlen (by simp [ofU8, htiplen]) (by omega) (by norm_num) $$ [tips tip]
      as %n ⟨tips, tip⟩
    · iframe
    rw [tips_step 512 _ hPall _ r.toNat (by omega) (by simp)]
    have hjoin := ownSlice_slice (GF := GF) (V := w8) (W64 ((2 + 16 * r.toNat : Nat) : Int))
      (W64 ((2 + 16 * r.toNat + 16 : Nat) : Int)) sig ds (ofU8 s)
      ⟨by omega, by omega, by omega⟩
    rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega), subslice_ofU8] at hjoin
    ihave Hs := hjoin.2 $$ [H1 H2 H3]
    · iframe
    rw [← List.map_set, List.set_getElem_self]
    simp only [Nat.cast_ofNat]
    wp_for_post
    iframe
    iexists (r + W32 1), r
    have hr1 : (r + W32 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]; omega
    rw [hr1, List.range_succ, List.map_append, List.map_singleton]
    iframe
    ipureintro; omega
  have hr : r.toNat = 32 := by
    have : ¬ r.toNat < 32 := by simpa [uint.Z] using hlt
    omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hr, show 512 - 16 * 32 = 0 from rfl, List.replicate_zero, List.append_nil]
  have hPall : ∀ p ∈ (List.range 32).map tip, p.length = 16 := by
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    rw [htip]
    exact BtcLean.Shrincs.wotsCChainIter_length (by
      simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega) ..
  set T := BtcLean.Shrincs.concat ((List.range 32).map tip) with hT
  have hTlen : T.length = 512 := by
    rw [hT, BtcLean.Shrincs.concat_length_of_forall hPall]; simp
  have hTo : (ofU8 T).length = 512 := by simp [ofU8, hTlen]
  have wt := array_window (V := w8) (GF := GF) tips_ptr 512 0 512 (ofU8 T)
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wt
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wt $$ tips with ⟨Hts, Htw⟩
  rw [List.take_of_length_le (by omega : (ofU8 T).length ≤ 512)]
  wp_apply wpWotsCCompress marshaled H t pkSeed _ T (DFrac.own 1) height index (by omega)
    $$ [Hr Hts] as ⟨Hr, Hts⟩
  · iframe
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
