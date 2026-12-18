import Shrincs.Xmss

/-!
  # Hypertree root from a signature

  `(*hasher).hypertreeRoot(&msg, sig, tree, leaf)` recovers the root of each
  of the five XMSS layers from its 704-byte slice of the signature, carrying
  the root up as the next layer's message, and moves to the parent tree with
  `leaf = uint32(tree & 511)` and `tree >>= 9`. This module proves it returns
  the spec's `hypertreeVerifyLoop` root, which `hypertreeVerify` compares
  with the public key's root. It passes `wpXmssRootFromSig`'s hypotheses and
  `chainEndsState` through.

  Checked claims:
  - `wpHypertreeRoot`: for a 3520-byte signature, `hypertreeRoot` returns
    `hypertreeVerifyLoop sig pkSeed 0 5 msg tree leaf`.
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

/-- **`hypertreeRoot` is the spec's hypertree climb.** On a hasher keyed to
`pkSeed`, `t.hypertreeRoot(&msg, sig, tree, leaf)` for a 16-byte message `m`
and a 3520-byte signature slice holding `s` returns
`hypertreeVerifyLoop s pkSeed 0 5 m tree leaf`, and gives the hasher, the
message and the signature back. -/
theorem wpHypertreeRoot (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics)
    (HC : SliceToNodeContract (GF := GF)) (HP : SliceToNodePtrContract (GF := GF))
    (HA : SliceToBytesContract (GF := GF) 560) (t : Loc) (pkSeed : List UInt8)
    (msg : Loc) (m : List UInt8) (dm : DFrac) (sig : GoSlice) (s : List UInt8) (ds : DFrac)
    (tree : w64) (leaf : w32) (hs : s.length = 3520) (hm : m.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ chainEndsState ∗ sig ↦*{ds} ofU8 s ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"hypertreeRoot"))
        (Val #msg)) (Val #sig)) (Val #tree)) (Val #leaf))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.hypertreeVerifyLoop s pkSeed 0 5 m
          tree.toNat leaf.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := HS.low; have := HS.high
  iintro %Φ ⟨#Hpkg, Hr, #Hce, Hs, Hm⟩ HΦ
  ihave %Hsl := ownSlice_len $$ Hs
  ihave %Hsw := ownSlice_wf $$ Hs
  have hslen : (ofU8 s).length = 3520 := by simp [ofU8, hs]
  have hlen : sint.Z sig.len = 3520 := by
    have h1 : 3520 = (sint.Z sig.len).toNat := hslen ▸ Hsl.1
    omega
  wp_method_call
  wp_call
  wp_auto
  ihave IH : iprop(∃ (r jv : w8) (tv : w64) (lv : w32) (mm : List UInt8),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "j" ∷ j_ptr ↦ jv ∗ "tree" ∷ tree_ptr ↦ tv ∗
      "leaf" ∷ leaf_ptr ↦ lv ∗
      "m" ∷ m_ptr ↦ (array.mk 16 (ofU8 mm) : GoArray w8 16) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "%Hinv" ∷ ⌜r.toNat ≤ 5 ∧ mm.length = 16 ∧
        BtcLean.Shrincs.hypertreeVerifyLoop s pkSeed 0 5 m tree.toNat leaf.toNat =
          BtcLean.Shrincs.hypertreeVerifyLoop s pkSeed r.toNat (5 - r.toNat) mm tv.toNat
            lv.toNat⌝) $$ [«$range_i» j tree leaf m Hr]
  · iexists _, _, _, _, m
    iframe
    ipureintro
    exact ⟨by decide, hm, rfl⟩
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W8 5)
  · have hr : r.toNat < 5 := by simpa [uint.Z] using hlt
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hlo : W64 (uint.Z r) * W64 704 = W64 ((704 * r.toNat : Nat) : Int) := by
      apply BitVec.eq_of_toNat_eq
      simp only [uint.Z, W64, BitVec.toNat_mul, BitVec.toNat_ofInt]
      push_cast
      omega
    rw [hlo]
    have hlo' := sint_W64_nat (704 * r.toNat) (by omega)
    have hb : 0 ≤ sint.Z (W64 ((704 * r.toNat : Nat) : Int)) ∧
        sint.Z (W64 ((704 * r.toNat : Nat) : Int)) ≤ sint.Z sig.len ∧
        sint.Z sig.len ≤ sint.Z sig.cap := by
      rw [hlo']; omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_auto
    have hcap : sint.Z (sig.cap - W64 ((704 * r.toNat : Nat) : Int)) =
        sint.Z sig.cap - (704 * r.toNat : Nat) := by
      rw [← hlo']
      have := hlo'
      word
    have hb2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 704) ∧
        sint.Z (W64 704) ≤ sint.Z (sig.cap - W64 ((704 * r.toNat : Nat) : Int)) := by
      rw [hcap, show sint.Z (W64 0) = 0 from rfl, show sint.Z (W64 704) = 704 from rfl]; omega
    simp only [hb2, _root_.and_self, ↓reduceIte]
    rw [slice_slice _ _ _ _ _ (by rw [hlo', show sint.Z (W64 0) = 0 from rfl]; omega)]
    rw [show W64 ((704 * r.toNat : Nat) : Int) + W64 0 = W64 ((704 * r.toNat : Nat) : Int) by
      simp, show W64 ((704 * r.toNat : Nat) : Int) + W64 704 =
        W64 ((704 * r.toNat + 704 : Nat) : Int) by
      apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
      push_cast; omega]
    have hhi' := sint_W64_nat (704 * r.toNat + 704) (by omega)
    have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 ((704 * r.toNat : Nat) : Int))
      (W64 ((704 * r.toNat + 704 : Nat) : Int)) sig ds (ofU8 s)
      ⟨by omega, by omega, by omega⟩
    rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega), subslice_ofU8] at hsplit
    icases hsplit.1 $$ Hs with ⟨S1, S2, S3⟩
    have hls : (BtcLean.Shrincs.slice s (704 * r.toNat) (704 * r.toNat + 704)).length = 704 := by
      simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
    wp_auto
    wp_apply wpXmssRootFromSig marshaled H HS HC HP HA t pkSeed lv _ _ ds m_ptr mm (DFrac.own 1) r
      tv hls Hinv.2.1 $$ [Hr S2 m] as ⟨Hr, S2, Hmm⟩
    · iframe; iexact Hce
    ihave Hs := hsplit.2 $$ [S1 S2 S3]
    · iframe
    wp_for_post
    iframe
    have hr1 : (r + W8 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W8 1 : w8).toNat = 1 from rfl]; omega
    have htv : (tv >>> W64 9).toNat = tv.toNat >>> 9 := by
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]; rfl
    have hlv : (W32 (uint.Z (tv &&& W64 511))).toNat = tv.toNat % 2 ^ 9 := by
      have h1 : (W64 511 : w64).toNat = 2 ^ 9 - 1 := rfl
      have h2 : (tv &&& W64 511).toNat = tv.toNat % 2 ^ 9 := by
        rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
      simp only [W32, uint.Z, h2, BitVec.toNat_ofInt]
      omega
    iexists (r + W8 1), r, (tv >>> W64 9), (W32 (uint.Z (tv &&& W64 511))), _
    iframe
    ipureintro
    refine ⟨by omega, ?_, ?_⟩
    · simp only [BtcLean.Shrincs.xmssPubkeyFromSig]
      exact merkleAuthRoot_length _ _ _ _ _ _ (by
        simp [BtcLean.Shrincs.wotsTwPubkeyFromSig])
    · rw [Hinv.2.2, hr1, htv, hlv, show 5 - r.toNat = (4 - r.toNat) + 1 by omega,
        show 5 - (r.toNat + 1) = 4 - r.toNat by omega]
      have h1 : BtcLean.Shrincs.sphxXmssSignatureSize = 704 := by decide
      have h2 : BtcLean.Shrincs.sphxXmssHeight = 9 := by decide
      simp only [BtcLean.Shrincs.hypertreeVerifyLoop, h1, h2]
      rw [show r.toNat * 704 = 704 * r.toNat by ring,
        show (r.toNat + 1) * 704 = 704 * r.toNat + 704 by ring]
  have hr : r.toNat = 5 := by
    have : ¬ r.toNat < 5 := by simpa [uint.Z] using hlt
    omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hfin : BtcLean.Shrincs.hypertreeVerifyLoop s pkSeed 0 5 m tree.toNat leaf.toNat = mm := by
    rw [Hinv.2.2, hr]; rfl
  rw [hfin]
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
