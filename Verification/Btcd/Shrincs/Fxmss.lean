import Shrincs.Xmss

/-!
  # FXMSS root from a signature

  `(*hasher).fxmssRootFromSig(index, height, sig, &digest)` recovers the
  WOTS+C public key of leaf `(index, height)` from the first 514 bytes of
  the signature and climbs `255 - height` levels of authentication path in
  the rest. The level counter is a `uint8` and the leaf index a `uint64`, so
  this module checks the two places the Go arithmetic could part from the
  spec's: `height + level + 1` cannot wrap, since `level < 255 - height`,
  and `index >> level` for `level ≥ 64` is zero in Go, as `index >>> level`
  is in the spec for an index below `2 ^ 64`.

  Beyond the hasher hypotheses it takes `SliceToNodeContract` for the
  sibling `node(auth[int(level)*n:][:n])`, and passes the WOTS+C recovery's
  `SliceToNodePtrContract`, `SliceToBytesContract 512` and `chainEndsState`
  through. Its slice bounds are all `int`, so it needs no
  `SliceU32Semantics`.

  Checked claims:
  - `wpFxmssRootFromSig`: for a signature of `514 + 16 * (255 - height)`
    bytes, Go's `(root, ok)` is `(root, true)` when the spec's
    `fxmssPubkeyFromSig index height sig digest pkSeed` is `some root` and
    `(node{}, false)` when it is `none`.
  - `bit0_u64`: Go's `x & 1 == 0` on a `uint64` says `x` is even.
  - `shiftRight_u64`: Go's `uint64` shift is the spec's natural-number
    shift for every shift count.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- Go's `x >> k` on a `uint64` is the spec's `x >>> k`, also when `k` is
64 or more and both are zero. -/
theorem shiftRight_u64 (x k : w64) : (x >>> k).toNat = x.toNat >>> k.toNat := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]

/-- Go's `x & 1 == 0` on a `uint64` says `x` is even. -/
theorem bit0_u64 (x : w64) : (x &&& W64 1 = W64 0) ↔ x.toNat % 2 = 0 := by
  have h1 : (W64 1 : w64).toNat = 2 ^ 1 - 1 := rfl
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
    simpa using h

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`fxmssRootFromSig` is the spec's FXMSS root recovery.** On a hasher
keyed to `pkSeed`, `t.fxmssRootFromSig(index, height, sig, &digest)` for a
signature slice holding `s` of `514 + 16 * (255 - height)` bytes and a
32-byte digest `dg` returns `(root, true)` when the spec's
`fxmssPubkeyFromSig index height s dg pkSeed` is `some root` and
`(node{}, false)` when it is `none`; it gives the hasher, the signature and
the digest back. -/
theorem wpFxmssRootFromSig (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HC : SliceToNodeContract (GF := GF))
    (HP : SliceToNodePtrContract (GF := GF)) (HA : SliceToBytesContract (GF := GF) 512)
    (t : Loc) (pkSeed : List UInt8)
    (index : w64) (height : w8) (sig : GoSlice) (s : List UInt8) (ds : DFrac)
    (digest : Loc) (dg : List UInt8) (dd : DFrac)
    (hs : s.length = 514 + 16 * (255 - height.toNat)) (hdg : dg.length = 32) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ chainEndsState ∗ sig ↦*{ds} ofU8 s ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) : IProp GF) }}
      (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"fxmssRootFromSig"))
        (Val #index)) (Val #height)) (Val #sig)) (Val #digest))
    {{ RET (PairV
          #(array.mk 16 (ofU8 ((BtcLean.Shrincs.fxmssPubkeyFromSig index.toNat height.toNat s dg
            pkSeed).getD (List.replicate 16 0))) : GoArray w8 16)
          #((BtcLean.Shrincs.fxmssPubkeyFromSig index.toNat height.toNat s dg pkSeed).isSome));
        hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Hr, #Hce, Hs, Hd⟩ HΦ
  ihave %Hsl := ownSlice_len $$ Hs
  ihave %Hsw := ownSlice_wf $$ Hs
  have hslen : (ofU8 s).length = 514 + 16 * (255 - height.toNat) := by simp [ofU8, hs]
  have hht := height.isLt
  have hlen : sint.Z sig.len = ((514 + 16 * (255 - height.toNat) : Nat) : Int) := by
    have h1 : 514 + 16 * (255 - height.toNat) = (sint.Z sig.len).toNat := hslen ▸ Hsl.1
    omega
  wp_method_call
  wp_call
  wp_auto
  have h0 : sint.Z (W64 0) = 0 := rfl
  have h514 : sint.Z (W64 514) = 514 := rfl
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 514) ∧
      sint.Z (W64 514) ≤ sint.Z sig.cap := by
    rw [h0, h514]; omega
  simp only [hb, _root_.and_self, ↓reduceIte]
  have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 0) (W64 514) sig ds (ofU8 s)
    ⟨by rw [h0], by rw [h0, h514]; omega, by rw [h514]; omega⟩
  rw [show sint.nat (W64 0) = 0 from rfl, show sint.nat (W64 514) = 514 from rfl,
    subslice_ofU8] at hsplit
  icases hsplit.1 $$ Hs with ⟨H1, H2, H3⟩
  have hw : (BtcLean.Shrincs.slice s 0 514).length = 514 := by
    simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
  wp_auto
  wp_apply wpWotsCPubKeyFromSig marshaled H HP HA t pkSeed (slice.slice sig w8 (W64 0) (W64 514))
    _ ds digest dg dd height index hw hdg $$ [Hr H2 Hd] as ⟨Hr, H2, Hd⟩
  · iframe; iexact Hce
  have hcs : BtcLean.Shrincs.wotsCChainsSize = 512 := by decide
  have hfh : BtcLean.Shrincs.fxmssHeight = 255 := by decide
  have hspec : BtcLean.Shrincs.fxmssPubkeyFromSig index.toNat height.toNat s dg pkSeed =
      (BtcLean.Shrincs.wotsCPubkeyFromSig (BtcLean.Shrincs.slice s 0 514) dg pkSeed height.toNat
        index.toNat).map (fun node0 => BtcLean.Shrincs.merkleAuthRoot pkSeed
          (fun h i => .fxmssTree (height.toNat + h) i) index.toNat
          (BtcLean.Shrincs.slice s 514 s.length) node0 (255 - height.toNat)) := by
    rcases h : BtcLean.Shrincs.wotsCPubkeyFromSig (BtcLean.Shrincs.slice s 0 514) dg pkSeed
      height.toNat index.toNat with _ | v <;>
    simp only [BtcLean.Shrincs.fxmssPubkeyFromSig, hcs, hfh, Nat.reduceAdd, h, Option.map_none,
      Option.map_some]
  rw [hspec]
  rcases hpk : BtcLean.Shrincs.wotsCPubkeyFromSig (BtcLean.Shrincs.slice s 0 514) dg pkSeed
    height.toNat index.toNat with _ | node0
  · simp only [Option.isSome_none, Bool.not_false, Option.map_none,
      Option.getD_none]
    wp_auto
    have hz : (array.mk 16 (ofU8 (List.replicate 16 0)) : GoArray w8 16) =
        zero_val (GoArray w8 16) := rfl
    rw [hz]
    ihave Hs := hsplit.2 $$ [H1 H2 H3]
    · iframe
    iapply HΦ
    iframe
  simp only [Option.isSome_some, Bool.not_true, Option.map_some, Option.getD_some]
  wp_auto
  have hb2 : 0 ≤ sint.Z (W64 514) ∧ sint.Z (W64 514) ≤ sint.Z sig.len ∧
      sint.Z sig.len ≤ sint.Z sig.cap := by
    rw [h514]; omega
  simp only [hb2, _root_.and_self, ↓reduceIte]
  wp_auto
  set auth := slice.slice sig w8 (W64 514) sig.len with hauthv
  have hauth : List.drop 514 (ofU8 s) = ofU8 (BtcLean.Shrincs.slice s 514 s.length) := by
    simp only [ofU8, BtcLean.Shrincs.slice]
    rw [List.take_of_length_le (by simp), List.map_drop]
  rw [hauth]
  set A := BtcLean.Shrincs.slice s 514 s.length with hA
  have hAlen : A.length = 16 * (255 - height.toNat) := by
    simp only [hA, BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
  ihave %Hal := ownSlice_len $$ H3
  ihave %Haw := ownSlice_wf $$ H3
  have hAo : (ofU8 A).length = 16 * (255 - height.toNat) := by simp [ofU8, hAlen]
  have halen : sint.Z auth.len = ((16 * (255 - height.toNat) : Nat) : Int) := by
    have h1 : 16 * (255 - height.toNat) = (sint.Z auth.len).toNat := hAo ▸ Hal.1
    omega
  have hn0 : node0.length = 16 := by
    have := hpk
    simp only [BtcLean.Shrincs.wotsCPubkeyFromSig] at this
    split at this
    · simp at this
    · simp only [Option.some.injEq] at this
      rw [← this]
      simp [BtcLean.Shrincs.tSf, BtcLean.Sha256.sha256_length]
  set parent : Nat → Nat → BtcLean.Shrincs.Address :=
    fun h i => .fxmssTree (height.toNat + h) i with hparent
  set root := fun k => BtcLean.Shrincs.merkleAuthRoot pkSeed parent index.toNat A node0 k
    with hroot
  have hdepth : (W8 255 - height).toNat = 255 - height.toNat := by
    rw [BitVec.toNat_sub, show (W8 255 : w8).toNat = 255 from rfl]; omega
  ihave IH : iprop(∃ (r lv : w8),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "level" ∷ level_ptr ↦ lv ∗
      "x" ∷ x_ptr ↦ (array.mk 16 (ofU8 (root r.toNat)) : GoArray w8 16) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "%Hr" ∷ ⌜r.toNat ≤ 255 - height.toNat⌝) $$ [«$range_i» level x Hr]
  · iexists _, _
    iframe
    rw [show (zero_val w8 : w8).toNat = 0 from rfl]
    simp only [hroot, BtcLean.Shrincs.merkleAuthRoot, List.range_zero, List.foldl_nil]
    iframe
    ipureintro; omega
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W8 255 - height)
  · have hr : r.toNat < 255 - height.toNat := by
      have h' : (r.toNat : Int) < ((W8 255 - height).toNat : Int) := hlt
      rw [hdepth] at h'; omega
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    wp_apply wpFxmssTreeAddr K (height + r + W8 1) (index >>> W64 (uint.Z r) >>> W64 1)
    have hhl : (height + r + W8 1).toNat = height.toNat + (r.toNat + 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_add, show (W8 1 : w8).toNat = 1 from rfl]; omega
    have hrw : (W64 (uint.Z r)).toNat = r.toNat := by
      simp only [uint.Z, W64, BitVec.toNat_ofInt]; omega
    have hsh : (index >>> W64 (uint.Z r) >>> W64 1).toNat = index.toNat >>> (r.toNat + 1) := by
      rw [shiftRight_u64, shiftRight_u64, hrw, show (W64 1 : w64).toNat = 1 from rfl,
        Nat.shiftRight_add]
    rw [hhl, hsh]
    have hlo : W64 (uint.Z r) * W64 16 = W64 ((16 * r.toNat : Nat) : Int) := by
      apply BitVec.eq_of_toNat_eq
      simp only [uint.Z, W64, BitVec.toNat_mul, BitVec.toNat_ofInt]
      push_cast
      omega
    rw [hlo]
    have hlo' := sint_W64_nat (16 * r.toNat) (by omega)
    have hcap0 : sint.Z auth.len ≤ sint.Z auth.cap := Haw.2
    have hb : 0 ≤ sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ∧
        sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ≤ sint.Z auth.len ∧
        sint.Z auth.len ≤ sint.Z auth.cap := by
      rw [hlo', halen]; omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_auto
    have hcap : sint.Z (auth.cap - W64 ((16 * r.toNat : Nat) : Int)) =
        sint.Z auth.cap - (16 * r.toNat : Nat) := by
      rw [← hlo']
      have := hlo'
      word
    have hb2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 16) ∧
        sint.Z (W64 16) ≤ sint.Z (auth.cap - W64 ((16 * r.toNat : Nat) : Int)) := by
      rw [hcap, show sint.Z (W64 0) = 0 from rfl, show sint.Z (W64 16) = 16 from rfl]; omega
    simp only [hb2, _root_.and_self, ↓reduceIte]
    rw [slice_slice _ _ _ _ _ (by rw [hlo', show sint.Z (W64 0) = 0 from rfl]; omega)]
    rw [show W64 ((16 * r.toNat : Nat) : Int) + W64 0 = W64 ((16 * r.toNat : Nat) : Int) by
      simp, show W64 ((16 * r.toNat : Nat) : Int) + W64 16 =
        W64 ((16 * r.toNat + 16 : Nat) : Int) by
      apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
      push_cast; omega]
    have hhi' := sint_W64_nat (16 * r.toNat + 16) (by omega)
    have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 ((16 * r.toNat : Nat) : Int))
      (W64 ((16 * r.toNat + 16 : Nat) : Int)) auth ds (ofU8 A)
      ⟨by omega, by omega, by omega⟩
    rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega), subslice_ofU8] at hsplit
    icases hsplit.1 $$ H3 with ⟨A1, A2, A3⟩
    have hsib : (BtcLean.Shrincs.slice A (16 * r.toNat) (16 * r.toNat + 16)).length = 16 := by
      simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hAlen]; omega
    wp_apply HC _ (ofU8 (BtcLean.Shrincs.slice A (16 * r.toNat) (16 * r.toNat + 16))) ds
      (by simp [ofU8, hsib]) $$ [A2] as A2
    · iframe
    have hbit := bit0_u64 (index >>> W64 (uint.Z r))
    rw [shiftRight_u64, hrw] at hbit
    have hlen_r : (root r.toNat).length = 16 :=
      merkleAuthRoot_length _ _ _ _ _ _ hn0
    have hstep := merkleAuthRoot_succ pkSeed parent index.toNat A node0 r.toNat
    rw [show r.toNat * 16 = 16 * r.toNat by ring,
      show (r.toNat + 1) * 16 = 16 * r.toNat + 16 by ring] at hstep
    have hr1 : (r + W8 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W8 1 : w8).toNat = 1 from rfl]; omega
    by_cases hbc : (index.toNat >>> r.toNat) % 2 = 1
    · simp only [show ¬ (index >>> W64 (uint.Z r) &&& W64 1 = W64 0) from
        fun h => by have := hbit.mp h; omega, decide_false]
      wp_auto
      wp_apply wpH2Rep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) sibling_ptr x_ptr _ _
        (DFrac.own 1) (DFrac.own 1) hsib hlen_r $$ [Hr adrs sibling x] as ⟨Hr, Ha, Hsib, Hx⟩
      · iframe
      wp_auto
      rw [show BtcLean.Shrincs.hashH pkSeed
          (BtcLean.Shrincs.Address.fxmssTree (height.toNat + (r.toNat + 1))
            (index.toNat >>> (r.toNat + 1)))
          (BtcLean.Shrincs.slice A (16 * r.toNat) (16 * r.toNat + 16) ++ root r.toNat) =
          root (r.toNat + 1) by
            rw [hroot]; dsimp only; rw [hstep]; simp only [hbc, ↓reduceIte, hparent]]
      ihave H3 := hsplit.2 $$ [A1 A2 A3]
      · iframe
      wp_for_post
      iframe
      iexists (r + W8 1), r
      rw [hr1]
      iframe
      ipureintro; omega
    · simp only [hbit.mpr (by omega), _root_.decide_true]
      wp_auto
      wp_apply wpH2Rep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) x_ptr sibling_ptr _ _
        (DFrac.own 1) (DFrac.own 1) hlen_r hsib $$ [Hr adrs sibling x] as ⟨Hr, Ha, Hx, Hsib⟩
      · iframe
      wp_auto
      rw [show BtcLean.Shrincs.hashH pkSeed
          (BtcLean.Shrincs.Address.fxmssTree (height.toNat + (r.toNat + 1))
            (index.toNat >>> (r.toNat + 1)))
          (root r.toNat ++ BtcLean.Shrincs.slice A (16 * r.toNat) (16 * r.toNat + 16)) =
          root (r.toNat + 1) by
            rw [hroot]; dsimp only; rw [hstep]; simp only [hbc, ↓reduceIte, hparent]]
      ihave H3 := hsplit.2 $$ [A1 A2 A3]
      · iframe
      wp_for_post
      iframe
      iexists (r + W8 1), r
      rw [hr1]
      iframe
      ipureintro; omega
  have hr : r.toNat = 255 - height.toNat := by
    have h' : ¬ (r.toNat : Int) < ((W8 255 - height).toNat : Int) := hlt
    rw [hdepth] at h'; omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  rw [hauth] at hsplit
  ihave Hs := hsplit.2 $$ [H1 H2 H3]
  · iframe
  rw [hr]
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
