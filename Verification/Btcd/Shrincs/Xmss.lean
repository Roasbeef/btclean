import Shrincs.WotsPubKey

/-!
  # XMSS root from a signature

  `(*hasher).xmssRootFromSig(keypair, sig, &msg, layer, tree)` recovers the
  WOTS-TW public key from the first 560 bytes of the signature and climbs
  the nine-level authentication path in the remaining 144 bytes with `h2`.
  This module proves it returns the spec's `xmssPubkeyFromSig`.

  Checked claims:
  - `merkleAuthRoot_succ`: one more level of the climb applies the step at
    level `k`.
  - `wpXmssRootFromSig`: for a 704-byte signature, `xmssRootFromSig` returns
    `xmssPubkeyFromSig keypair sig msg pkSeed layer tree`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- Climbing `k + 1` levels of an authentication path is climbing `k` levels
and then hashing in the sibling at level `k`, on the left when bit `k` of
the leaf index is set. -/
theorem merkleAuthRoot_succ (pkSeed : List UInt8) (parent : Nat → Nat → BtcLean.Shrincs.Address)
    (leafIndex : Nat) (auth node : List UInt8) (k : Nat) :
    BtcLean.Shrincs.merkleAuthRoot pkSeed parent leafIndex auth node (k + 1) =
      if (leafIndex >>> k) % 2 = 1 then
        BtcLean.Shrincs.hashH pkSeed (parent (k + 1) (leafIndex >>> (k + 1)))
          (BtcLean.Shrincs.slice auth (k * 16) ((k + 1) * 16) ++
            BtcLean.Shrincs.merkleAuthRoot pkSeed parent leafIndex auth node k)
      else
        BtcLean.Shrincs.hashH pkSeed (parent (k + 1) (leafIndex >>> (k + 1)))
          (BtcLean.Shrincs.merkleAuthRoot pkSeed parent leafIndex auth node k ++
            BtcLean.Shrincs.slice auth (k * 16) ((k + 1) * 16)) := by
  simp only [BtcLean.Shrincs.merkleAuthRoot, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- Climbing an authentication path from a 16-byte node gives a 16-byte
node. -/
theorem merkleAuthRoot_length (pkSeed : List UInt8) (parent : Nat → Nat → BtcLean.Shrincs.Address)
    (leafIndex : Nat) (auth node : List UInt8) (k : Nat) (h : node.length = 16) :
    (BtcLean.Shrincs.merkleAuthRoot pkSeed parent leafIndex auth node k).length = 16 := by
  induction k with
  | zero => simpa [BtcLean.Shrincs.merkleAuthRoot] using h
  | succ k ih =>
    rw [merkleAuthRoot_succ]
    split <;> exact BtcLean.Shrincs.hashH_length ..

/-- Go's `(x >> k) & 1 == 1` on a `uint32` is the spec's `(x >>> k) % 2 = 1`. -/
theorem bit_u32 (x : w32) (k : w64) :
    ((x >>> k) &&& W32 1 = W32 1) ↔ (x.toNat >>> k.toNat) % 2 = 1 := by
  have h1 : (W32 1 : w32).toNat = 2 ^ 1 - 1 := rfl
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod, BitVec.ushiftRight_eq',
      BitVec.toNat_ushiftRight] at this
    simpa using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod, BitVec.ushiftRight_eq',
      BitVec.toNat_ushiftRight]
    simpa using h

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`xmssRootFromSig` is the spec's XMSS root recovery.** On a hasher keyed
to `pkSeed`, `t.xmssRootFromSig(keypair, sig, &msg, layer, tree)` for a
704-byte signature slice holding `s` and a 16-byte message `m` returns
`xmssPubkeyFromSig keypair s m pkSeed layer tree`, and gives the hasher, the
signature and the message back. -/
theorem wpXmssRootFromSig (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics)
    (HC : SliceToNodeContract (GF := GF)) (t : Loc) (pkSeed : List UInt8)
    (keypair : w32) (sig : GoSlice) (s : List UInt8) (ds : DFrac) (msg : Loc) (m : List UInt8)
    (dm : DFrac) (layer : w8) (tree : w64) (hs : s.length = 704) (hm : m.length = 16) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) : IProp GF) }}
      (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"xmssRootFromSig"))
        (Val #keypair)) (Val #sig)) (Val #msg)) (Val #layer)) (Val #tree))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.xmssPubkeyFromSig keypair.toNat s m pkSeed
          layer.toNat tree.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗
        msg ↦{dm} (array.mk 16 (ofU8 m) : GoArray w8 16) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := HS.low; have := HS.high
  iintro %Φ ⟨#Hpkg, Hr, Hs, Hm⟩ HΦ
  ihave %Hsl := ownSlice_len $$ Hs
  ihave %Hsw := ownSlice_wf $$ Hs
  have hslen : (ofU8 s).length = 704 := by simp [ofU8, hs]
  have hlen : sint.Z sig.len = 704 := by
    have h1 : 704 = (sint.Z sig.len).toNat := hslen ▸ Hsl.1
    omega
  wp_method_call
  wp_call
  wp_auto
  have h0 : sint.Z (W64 0) = 0 := rfl
  have h560 : sint.Z (W64 560) = 560 := rfl
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 560) ∧
      sint.Z (W64 560) ≤ sint.Z sig.cap := by
    rw [h0, h560]; omega
  simp only [hb, _root_.and_self, ↓reduceIte]
  have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 0) (W64 560) sig ds (ofU8 s)
    ⟨by rw [h0], by rw [h0, h560]; omega, by rw [h560]; omega⟩
  rw [show sint.nat (W64 0) = 0 from rfl, show sint.nat (W64 560) = 560 from rfl,
    subslice_ofU8] at hsplit
  icases hsplit.1 $$ Hs with ⟨H1, H2, H3⟩
  have hw : (BtcLean.Shrincs.slice s 0 560).length = 560 := by
    simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
  wp_auto
  wp_apply wpWotsTWPubKeyFromSig marshaled H HS HC t pkSeed (slice.slice sig w8 (W64 0) (W64 560))
    _ ds msg m dm layer tree keypair hw hm $$ [Hr H2 Hm] as ⟨Hr, H2, Hm⟩
  · iframe
  have hb2 : 0 ≤ sint.Z (W64 560) ∧ sint.Z (W64 560) ≤ sint.Z sig.len ∧
      sint.Z sig.len ≤ sint.Z sig.cap := by
    rw [h560]; omega
  simp only [hb2, _root_.and_self, ↓reduceIte]
  wp_auto
  set auth := slice.slice sig w8 (W64 560) sig.len with hauthv
  have hauth : List.drop 560 (ofU8 s) = ofU8 (BtcLean.Shrincs.slice s 560 704) := by
    simp only [ofU8, BtcLean.Shrincs.slice]
    rw [List.take_of_length_le (by simp [hs]), List.map_drop]
  rw [hauth]
  set A := BtcLean.Shrincs.slice s 560 704 with hA
  have hAlen : A.length = 144 := by
    simp only [hA, BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; rfl
  ihave %Hal := ownSlice_len $$ H3
  ihave %Haw := ownSlice_wf $$ H3
  have hAo : (ofU8 A).length = 144 := by simp [ofU8, hAlen]
  have hacap : 144 ≤ sint.Z auth.cap := by
    have h1 : 144 = (sint.Z auth.len).toNat := hAo ▸ Hal.1
    omega
  set node0 := BtcLean.Shrincs.wotsTwPubkeyFromSig (BtcLean.Shrincs.slice s 0 560) m pkSeed
    layer.toNat tree.toNat keypair.toNat with hnode0
  have hn0 : node0.length = 16 := by
    simp [hnode0, BtcLean.Shrincs.wotsTwPubkeyFromSig, BtcLean.Shrincs.tSl,
      BtcLean.Sha256.sha256_length]
  set parent : Nat → Nat → BtcLean.Shrincs.Address :=
    fun h i => .xmssTree layer.toNat tree.toNat h i with hparent
  set root := fun k => BtcLean.Shrincs.merkleAuthRoot pkSeed parent keypair.toNat A node0 k
    with hroot
  ihave IH : iprop(∃ (r kv : w32),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "k" ∷ k_ptr ↦ kv ∗
      "x" ∷ x_ptr ↦ (array.mk 16 (ofU8 (root r.toNat)) : GoArray w8 16) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "%Hr" ∷ ⌜r.toNat ≤ 9⌝) $$ [«$range_i» k x Hr]
  · iexists _, _
    iframe
    rw [show (zero_val w32 : w32).toNat = 0 from rfl]
    simp only [hroot, BtcLean.Shrincs.merkleAuthRoot, List.range_zero, List.foldl_nil]
    iframe
    ipureintro; omega
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W32 9)
  · have hr : r.toNat < 9 := by simpa [uint.Z] using hlt
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hr1 : (r + W32 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]; omega
    have hsh : (keypair >>> W64 (uint.Z (r + W32 1))).toNat = keypair.toNat >>> (r.toNat + 1) := by
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
      congr 1
      simp only [uint.Z, hr1, W64, BitVec.toNat_ofInt]
      omega
    wp_apply wpXmssTreeAddr K layer tree (r + W32 1) (keypair >>> W64 (uint.Z (r + W32 1)))
    rw [hr1, hsh]
    rw [uint_mul16 r (by omega), uint_succ_mul16 r (by omega)]
    have hlo := sint_W64_nat (16 * r.toNat) (by omega)
    have hhi := sint_W64_nat (16 * r.toNat + 16) (by omega)
    have hb : 0 ≤ sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ∧
        sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ≤ sint.Z (W64 ((16 * r.toNat + 16 : Nat) : Int)) ∧
        sint.Z (W64 ((16 * r.toNat + 16 : Nat) : Int)) ≤ sint.Z auth.cap := by
      rw [hlo, hhi]; omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 ((16 * r.toNat : Nat) : Int))
      (W64 ((16 * r.toNat + 16 : Nat) : Int)) auth ds (ofU8 A)
      ⟨by omega, by omega, by have h1 : 144 = (sint.Z auth.len).toNat := hAo ▸ Hal.1; omega⟩
    rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega), subslice_ofU8] at hsplit
    icases hsplit.1 $$ H3 with ⟨A1, A2, A3⟩
    have hsib : (BtcLean.Shrincs.slice A (16 * r.toNat) (16 * r.toNat + 16)).length = 16 := by
      simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hAlen]; omega
    wp_apply HC _ (ofU8 (BtcLean.Shrincs.slice A (16 * r.toNat) (16 * r.toNat + 16))) ds
      (by simp [ofU8, hsib]) $$ [A2] as A2
    · iframe
    have hrw : (W64 (uint.Z r)).toNat = r.toNat := by
      simp only [uint.Z, W64, BitVec.toNat_ofInt]; omega
    have hbit := bit_u32 keypair (W64 (uint.Z r))
    rw [hrw] at hbit
    have hlen_r : (root r.toNat).length = 16 :=
      merkleAuthRoot_length _ _ _ _ _ _ hn0
    have hstep := merkleAuthRoot_succ pkSeed parent keypair.toNat A node0 r.toNat
    rw [show r.toNat * 16 = 16 * r.toNat by ring,
      show (r.toNat + 1) * 16 = 16 * r.toNat + 16 by ring] at hstep
    by_cases hbc : (keypair.toNat >>> r.toNat) % 2 = 1
    · simp only [hbit.mpr hbc, _root_.decide_true]
      wp_auto
      wp_apply wpH2Rep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) sibling_ptr x_ptr _ _
        (DFrac.own 1) (DFrac.own 1) hsib hlen_r $$ [Hr adrs sibling x] as ⟨Hr, Ha, Hsib, Hx⟩
      · iframe
      wp_auto
      rw [show BtcLean.Shrincs.hashH pkSeed
          (BtcLean.Shrincs.Address.xmssTree layer.toNat tree.toNat (r.toNat + 1)
            (keypair.toNat >>> (r.toNat + 1)))
          (BtcLean.Shrincs.slice A (16 * r.toNat) (16 * r.toNat + 16) ++ root r.toNat) =
          root (r.toNat + 1) by
            rw [hroot]; dsimp only; rw [hstep]; simp only [hbc, ↓reduceIte, hparent]]
      ihave H3 := hsplit.2 $$ [A1 A2 A3]
      · iframe
      wp_for_post
      iframe
      iexists (r + W32 1), r
      rw [hr1]
      iframe
      ipureintro; omega
    · simp only [show ¬ (keypair >>> W64 (uint.Z r) &&& W32 1 = W32 1) from
        fun h => hbc (hbit.mp h), decide_false]
      wp_auto
      wp_apply wpH2Rep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) x_ptr sibling_ptr _ _
        (DFrac.own 1) (DFrac.own 1) hlen_r hsib $$ [Hr adrs sibling x] as ⟨Hr, Ha, Hx, Hsib⟩
      · iframe
      wp_auto
      rw [show BtcLean.Shrincs.hashH pkSeed
          (BtcLean.Shrincs.Address.xmssTree layer.toNat tree.toNat (r.toNat + 1)
            (keypair.toNat >>> (r.toNat + 1)))
          (root r.toNat ++ BtcLean.Shrincs.slice A (16 * r.toNat) (16 * r.toNat + 16)) =
          root (r.toNat + 1) by
            rw [hroot]; dsimp only; rw [hstep]; simp only [hbc, ↓reduceIte, hparent]]
      ihave H3 := hsplit.2 $$ [A1 A2 A3]
      · iframe
      wp_for_post
      iframe
      iexists (r + W32 1), r
      rw [hr1]
      iframe
      ipureintro; omega
  have hr : r.toNat = 9 := by
    have : ¬ r.toNat < 9 := by simpa [uint.Z] using hlt
    omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hauth] at hsplit
  ihave Hs := hsplit.2 $$ [H1 H2 H3]
  · iframe
  have hspec : root 9 = BtcLean.Shrincs.xmssPubkeyFromSig keypair.toNat s m pkSeed layer.toNat
      tree.toNat := by
    have h1 : BtcLean.Shrincs.wotsTwChainsSize = 560 := by decide
    have h2 : BtcLean.Shrincs.sphxXmssSignatureSize = 704 := by decide
    have h3 : BtcLean.Shrincs.sphxXmssHeight = 9 := by decide
    simp only [hroot, BtcLean.Shrincs.xmssPubkeyFromSig, h1, h2, h3]
    rfl
  rw [hr, hspec]
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
