import Shrincs.HGrind
import Shrincs.WotsIndexes
import Shrincs.Address

/-!
  # WOTS+C digest mapping

  `(*hasher).wotsCMapDigest(digest, height, index, counter)` hashes the
  digest with `H_grind` under the grinding address of the leaf, splits the
  16-byte result into 32 four-bit digits and reports whether they sum to
  `WOTS_C_CONSTANT_SUM` (240). This module proves it returns the spec's
  digits and the spec's verdict: Go's `ok` is `true` exactly when the spec's
  `wotsCMapDigest` is `some` of those digits. The 32-bit sum cannot wrap,
  since each digit is below 16.

  Checked claims:
  - `wpWotsCMapDigest`: the returned array is the spec's digits and the
    returned flag says whether they sum to the constant.
  - `wotsCMapDigest_eq`: the spec's `wotsCMapDigest` is `some` of those
    digits when they sum to the constant and `none` otherwise.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The 32 four-bit digits of the `H_grind` hash of a WOTS+C leaf's
grinding counter, as the spec's `wotsCMapDigest` computes them. -/
def wotsCDigits (pkSeed dg : List UInt8) (height index counter : Nat) : List Nat :=
  BtcLean.Shrincs.base2b (BtcLean.Shrincs.hGrind pkSeed
    (.wotsCGrind height index) dg counter) 4 32

/-- The spec's `wotsCMapDigest` is `some` of `wotsCDigits` when those digits
sum to 240 and `none` otherwise. -/
theorem wotsCMapDigest_eq (pkSeed dg : List UInt8) (height index counter : Nat) :
    BtcLean.Shrincs.wotsCMapDigest pkSeed dg height index counter =
      if (wotsCDigits pkSeed dg height index counter).sum = 240 then
        some (wotsCDigits pkSeed dg height index counter) else none := by
  have h1 : BtcLean.Shrincs.wotsCChainCount = 32 := by decide
  have h2 : BtcLean.Shrincs.wotsCConstantSum = 240 := by decide
  unfold BtcLean.Shrincs.wotsCMapDigest wotsCDigits
  rw [h1, h2]
  rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`wotsCMapDigest` is the spec's digest mapping.** On a hasher keyed to
`pkSeed`, `t.wotsCMapDigest(digest, height, index, counter)` for a 32-byte
digest array holding `dg` returns the 32 digits `wotsCDigits pkSeed dg height
index counter`, each as a 32-bit word, and `true` exactly when they sum to 240,
and gives the hasher and the digest back. -/
theorem wpWotsCMapDigest (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (t : Loc) (pkSeed : List UInt8)
    (digest : Loc) (dg : List UInt8) (dd : DFrac) (height : w8) (index : w64) (counter : w16)
    (hdg : dg.length = 32) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) : IProp GF) }}
      (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"wotsCMapDigest"))
        (Val #digest)) (Val #height)) (Val #index)) (Val #counter))
    {{ RET (PairV
          #(array.mk 32 ((wotsCDigits pkSeed dg height.toNat index.toNat counter.toNat).map
            (fun d => BitVec.ofNat 32 d)) : GoArray w32 32)
          #(decide ((wotsCDigits pkSeed dg height.toNat index.toNat counter.toNat).sum = 240)));
        hasherRep marshaled t pkSeed ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr, Hd⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpWotsCGrindAddr K height index
  wp_apply wpHGrindRep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) digest dg dd counter hdg
    $$ [Hr adrs Hd] as ⟨Hr, Ha, Hd⟩
  · iframe
  wp_auto
  simp (disch := decide) only [TxscriptHash.sint_W64_lit]
  set G := BtcLean.Shrincs.hGrind pkSeed
    (BtcLean.Shrincs.Address.wotsCGrind height.toNat index.toNat) dg counter.toNat with hG
  have hGlen : G.length = 16 := by
    simp [hG, BtcLean.Shrincs.hGrind, BtcLean.Sha256.sha256_length]
  have wm := array_window (V := w8) (GF := GF) hashed_ptr 16 0 16 (ofU8 G)
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  have wi := array_window (V := w32) (GF := GF) idx_ptr 32 0 32 (zero_val (GoArray w32 32)).arr
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wm wi
  icases wm $$ hashed with ⟨Hms, Hmw⟩
  icases wi $$ idx with ⟨His, Hiw⟩
  wp_apply wpBase2b K _ _ (DFrac.own 1) (W64 4) _ (List.take 32 (zero_val (GoArray w32 32)).arr)
    (by decide) (by decide) $$ [Hms His] with ⟨Hms, His⟩
  · iframe
  have hGo : (ofU8 G).length = 16 := by simp [ofU8, hGlen]
  rw [List.take_of_length_le (by omega : (ofU8 G).length ≤ 16), TxscriptCrypto.toU8_ofU8,
    show (List.take 32 (List.replicate 32 (zero_val w32))).length = 32 by simp]
  ihave Hh := Hmw $$ %_ %hGo Hms
  rw [List.drop_of_length_le (by omega : (ofU8 G).length ≤ 16), List.append_nil]
  set D := wotsCDigits pkSeed dg height.toNat index.toNat counter.toNat with hD
  have hDdef : BtcLean.Shrincs.base2b G 4 32 = D := rfl
  rw [hDdef]
  have hDlen : D.length = 32 := BtcLean.Shrincs.base2b_length ..
  have hDlt : ∀ d ∈ D, d < 16 := fun d hd => BtcLean.Shrincs.base2b_lt _ _ _ d hd
  ihave Hidx := Hiw $$ %_ %(by simp [hDlen]) His
  rw [show List.drop 32 (zero_val (GoArray w32 32)).arr = [] from rfl, List.append_nil]
  wp_auto
  ihave IH : iprop(∃ (k : w64) (kv : w32),
      "i" ∷ i_ptr ↦ k ∗ "v" ∷ v_ptr ↦ kv ∗
      "sum" ∷ sum_ptr ↦ (BitVec.ofNat 32 (D.take (sint.Z k).toNat).sum : w32) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 32⌝) $$ [i v sum]
  · iexists _, _
    iframe
    simp only [sint.Z]
    rw [show (BitVec.toInt (W64 0)).toNat = 0 from rfl]
    simp only [List.take_zero, List.sum_nil]
    iframe
    ipureintro; decide
  wp_for IH
  rw [show sint.Z (W64 32) = 32 from rfl]
  wp_if_destruct
  · have hkD : (sint.Z k).toNat < D.length := by omega
    rw [show sint.nat k = (sint.Z k).toNat from rfl]
    simp only [Hk.1, ↓reduceIte, List.getElem?_map, List.getElem?_eq_getElem hkD, Option.map_some]
    wp_auto
    wp_for_post
    have hk1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    have hsum : (D.take ((sint.Z k).toNat + 1)).sum =
        (D.take (sint.Z k).toNat).sum + D[(sint.Z k).toNat] := by
      rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hkD]; simp
    rw [← BitVec.ofNat_add]
    iframe
    iexists (k + W64 1), _
    iframe
    rw [hk1, show (sint.Z k + 1).toNat = (sint.Z k).toNat + 1 by omega, hsum]
    iframe
    ipureintro; omega
  have hk32 : (sint.Z k).toNat = 32 := by omega
  rw [hk32, List.take_of_length_le (by omega)]
  have hle := sum_take_le D hDlt 32
  rw [List.take_of_length_le (by omega)] at hle
  have heq : (BitVec.ofNat 32 D.sum = W32 240) ↔ D.sum = 240 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro h; rw [h]; rfl
  simp only [heq]
  iapply HΦ; iframe

end
end ShrincsGo
end Perennial
