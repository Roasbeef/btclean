import Shrincs.Xmss

/-!
  # FORS public key from a signature

  `(*hasher).forsPubKeyFromSig(sig, digest, layer, tree, keypair)` splits
  the digest into ten 13-bit leaf indexes, and for each of the ten trees
  hashes the revealed preimage with `f`, climbs the 13-level authentication
  path with `h2`, and copies the root into a 160-byte buffer, which it
  compresses with `tweak`. This module proves it returns the spec's
  `forsPubkeyFromSig`. The `uint32` leaf index `i << 13 + idx[i]` cannot
  wrap, since `i < 10` and `idx[i] < 2 ^ 13`.

  Checked claims:
  - `wpForsPubKeyFromSig`: for a 2240-byte signature, `forsPubKeyFromSig`
    returns `forsPubkeyFromSig sig digest pkSeed layer tree keypair`.
  - `forsPubkeyFromSig_eq`: the spec's FORS key is `T_k` of the ten
    `forsTreeRoot`s.
  - `slice_slice_spec`: a slice of a slice is a slice of the original.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The root of FORS tree `i` that a signature `s` implies, for leaf digits
`D`: `F` of the tree's revealed preimage, climbed through its 13-level
authentication path, as the spec's `forsPubkeyFromSig` computes it. -/
def forsTreeRoot (s : List UInt8) (D : List Nat) (pkSeed : List UInt8)
    (layer tree keypair i : Nat) : List UInt8 :=
  let leaf := i * 2 ^ 13 + D.getD i 0
  BtcLean.Shrincs.merkleAuthRoot pkSeed (fun h j => .forsTree layer tree keypair h j) leaf
    (BtcLean.Shrincs.slice s (i * 224 + 16) (i * 224 + 224))
    (BtcLean.Shrincs.hashF pkSeed (.forsTree layer tree keypair 0 leaf)
      (BtcLean.Shrincs.slice s (i * 224) (i * 224 + 16))) 13

/-- A slice of a slice is a slice of the original, when the inner range
fits in the outer. -/
theorem slice_slice_spec (x : List UInt8) (a b c d : Nat) (h : a + d ≤ b) :
    BtcLean.Shrincs.slice (BtcLean.Shrincs.slice x a b) c d =
      BtcLean.Shrincs.slice x (a + c) (a + d) := by
  simp only [BtcLean.Shrincs.slice, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

/-- The spec's FORS key recovery is `T_k` of the ten tree roots
`forsTreeRoot`, for the digest's 13-bit digits. -/
theorem forsPubkeyFromSig_eq (s dg pkSeed : List UInt8) (layer tree keypair : Nat) :
    BtcLean.Shrincs.forsPubkeyFromSig s dg pkSeed layer tree keypair =
      BtcLean.Shrincs.tK pkSeed (.forsRoots layer tree keypair) (BtcLean.Shrincs.concat
        ((List.range 10).map (forsTreeRoot s (BtcLean.Shrincs.base2b dg 13 10) pkSeed layer tree
          keypair))) := by
  have h1 : BtcLean.Shrincs.sphxForsHeight = 13 := by decide
  have h2 : BtcLean.Shrincs.sphxForsCount = 10 := by decide
  unfold BtcLean.Shrincs.forsPubkeyFromSig
  rw [h1, h2]
  dsimp only
  refine congrArg (fun l => BtcLean.Shrincs.tK pkSeed (.forsRoots layer tree keypair)
    (BtcLean.Shrincs.concat l)) ?_
  apply List.map_congr_left
  intro i _
  simp only [forsTreeRoot]
  rw [show i * 16 * (13 + 1) = i * 224 by ring, show i * 224 + 16 * (13 + 1) = i * 224 + 224 by
    ring]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`forsPubKeyFromSig` is the spec's FORS key recovery.** On a hasher
keyed to `pkSeed`, `t.forsPubKeyFromSig(sig, digest, layer, tree, keypair)`
for a signature slice holding `s` of 2240 bytes and a digest slice holding
`dg` returns `forsPubkeyFromSig s dg pkSeed layer tree keypair`, and gives
the hasher, the signature and the digest back. -/
theorem wpForsPubKeyFromSig (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled) (HS : SliceU32Semantics)
    (HC : SliceToNodeContract (GF := GF)) (t : Loc) (pkSeed : List UInt8)
    (sig : GoSlice) (s : List UInt8) (ds : DFrac) (digest : GoSlice) (dg : List UInt8)
    (dd : DFrac) (layer : w8) (tree : w64) (keypair : w32) (hs : s.length = 2240) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗
        digest ↦*{dd} ofU8 dg : IProp GF) }}
      (App (App (App (App (App
        (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"forsPubKeyFromSig"))
        (Val #sig)) (Val #digest)) (Val #layer)) (Val #tree)) (Val #keypair))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.forsPubkeyFromSig s dg pkSeed layer.toNat
          tree.toNat keypair.toNat)) : GoArray w8 16);
        hasherRep marshaled t pkSeed ∗ sig ↦*{ds} ofU8 s ∗ digest ↦*{dd} ofU8 dg }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type
  have := HS.low; have := HS.high; have := HS.lowArray
  iintro %Φ ⟨#Hpkg, Hr, Hs, Hd⟩ HΦ
  ihave %Hsl := ownSlice_len $$ Hs
  ihave %Hsw := ownSlice_wf $$ Hs
  have hslen : (ofU8 s).length = 2240 := by simp [ofU8, hs]
  have hlen : sint.Z sig.len = 2240 := by
    have h1 : 2240 = (sint.Z sig.len).toNat := hslen ▸ Hsl.1
    omega
  wp_method_call
  wp_call
  wp_auto
  have wi := array_window (V := w32) (GF := GF) idx_ptr 10 0 10 (zero_val (GoArray w32 10)).arr
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wi
  icases wi $$ idx with ⟨His, Hiw⟩
  rw [show sint.Z (W64 0) = 0 from rfl]
  wp_apply wpBase2b K _ _ dd (W64 13) _ (List.take 10 (zero_val (GoArray w32 10)).arr)
    (by decide) (by decide) $$ [Hd His] with ⟨Hd, His⟩
  · iframe
  rw [TxscriptCrypto.toU8_ofU8,
    show (List.take 10 (List.replicate 10 (zero_val w32))).length = 10 by simp]
  set D := BtcLean.Shrincs.base2b dg 13 10 with hD
  have hDlen : D.length = 10 := BtcLean.Shrincs.base2b_length ..
  have hDlt : ∀ d ∈ D, d < 2 ^ 13 := fun d hd => BtcLean.Shrincs.base2b_lt _ _ _ d hd
  ihave Hidx := Hiw $$ %_ %(by simp [hDlen]) His
  rw [show List.drop 10 (zero_val (GoArray w32 10)).arr = [] from rfl, List.append_nil]
  set root : Nat → List UInt8 := fun i => forsTreeRoot s D pkSeed layer.toNat tree.toNat
    keypair.toNat i with hroot
  ihave IH : iprop(∃ (r iv : w32),
      "ri" ∷ «$range_i_ptr» ↦ r ∗ "i" ∷ i_ptr ↦ iv ∗
      "roots" ∷ roots_ptr ↦ (array.mk 160 (ofU8 (BtcLean.Shrincs.concat
          ((List.range r.toNat).map root)) ++ List.replicate (160 - 16 * r.toNat) (W8 0)) :
          GoArray w8 160) ∗
      "Hr" ∷ hasherRep marshaled t pkSeed ∗
      "%Hr" ∷ ⌜r.toNat ≤ 10⌝) $$ [«$range_i» i roots Hr]
  · iexists _, _
    iframe
    rw [show (zero_val w32 : w32).toNat = 0 from rfl]
    simp only [List.range_zero, List.map_nil, BtcLean.Shrincs.concat, List.flatten_nil, ofU8,
      Nat.mul_zero, Nat.sub_zero, List.nil_append]
    iframe
    ipureintro; omega
  wp_for IH
  by_cases hlt : uint.Z r < uint.Z (W32 10)
  · have hr : r.toNat < 10 := by simpa [uint.Z] using hlt
    simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    have hlo : W64 (uint.Z (r * W32 16 * W32 14)) = W64 ((224 * r.toNat : Nat) : Int) := by
      congr 1
      simp only [uint.Z, BitVec.toNat_mul, show (W32 16 : w32).toNat = 16 from rfl,
        show (W32 14 : w32).toNat = 14 from rfl]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      push_cast; ring
    rw [hlo]
    have hlo' := sint_W64_nat (224 * r.toNat) (by omega)
    have hb : 0 ≤ sint.Z (W64 ((224 * r.toNat : Nat) : Int)) ∧
        sint.Z (W64 ((224 * r.toNat : Nat) : Int)) ≤ sint.Z sig.len ∧
        sint.Z sig.len ≤ sint.Z sig.cap := by
      rw [hlo']; omega
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_auto
    have hri : sint.Z (W64 (uint.Z r)) = (r.toNat : Int) := by
      have := sint_W64_nat r.toNat (by omega); simpa [uint.Z] using this
    have hib : 0 ≤ sint.Z (W64 (uint.Z r)) ∧ sint.Z (W64 (uint.Z r)) < 10 := by
      rw [hri]; omega
    simp only [hib, _root_.and_self, ↓reduceIte]
    rw [hri]
    have hrD : r.toNat < D.length := by omega
    icases array_acc (V := w32) idx_ptr (r.toNat : Int) _ _ _ (BitVec.ofNat 32 D[r.toNat])
      (by omega) (by simp [List.getElem?_map, List.getElem?_eq_getElem hrD]) $$ Hidx with
      ⟨He, Hidx⟩
    wp_auto
    ihave Hidx := Hidx $$ %_ He
    rw [show ((r.toNat : Int)).toNat = r.toNat from rfl,
      show (array.mk 10 (List.map (fun d => BitVec.ofNat 32 d) D) : GoArray w32 10).arr =
        List.map (fun d => BitVec.ofNat 32 d) D from rfl, ← List.map_set, List.set_getElem_self]
    have hDr : D[r.toNat] < 2 ^ 13 := hDlt _ (List.getElem_mem hrD)
    set leafN := r.toNat * 2 ^ 13 + D.getD r.toNat 0 with hleafN
    have hleaf : (r <<< W64 13 + BitVec.ofNat 32 D[r.toNat]).toNat = leafN := by
      rw [hleafN, List.getD_eq_getElem _ _ hrD]
      have hsh : (r <<< W64 13).toNat = r.toNat * 2 ^ 13 % 2 ^ 32 := by
        rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl
      rw [BitVec.toNat_add, hsh, BitVec.toNat_ofNat]
      omega
    have hcap : sint.Z (sig.cap - W64 ((224 * r.toNat : Nat) : Int)) =
        sint.Z sig.cap - (224 * r.toNat : Nat) := by
      rw [← hlo']
      have := hlo'
      word
    have hb2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 16) ∧
        sint.Z (W64 16) ≤ sint.Z (sig.cap - W64 ((224 * r.toNat : Nat) : Int)) := by
      rw [hcap, show sint.Z (W64 0) = 0 from rfl, show sint.Z (W64 16) = 16 from rfl]; omega
    simp only [hb2, _root_.and_self, ↓reduceIte]
    rw [slice_slice _ _ _ _ _ (by rw [hlo', show sint.Z (W64 0) = 0 from rfl]; omega)]
    rw [show W64 ((224 * r.toNat : Nat) : Int) + W64 0 = W64 ((224 * r.toNat : Nat) : Int) by
      simp, show W64 ((224 * r.toNat : Nat) : Int) + W64 16 =
        W64 ((224 * r.toNat + 16 : Nat) : Int) by
      apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
      push_cast; omega]
    have hhi' := sint_W64_nat (224 * r.toNat + 16) (by omega)
    have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 ((224 * r.toNat : Nat) : Int))
      (W64 ((224 * r.toNat + 16 : Nat) : Int)) sig ds (ofU8 s)
      ⟨by omega, by omega, by omega⟩
    rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega), subslice_ofU8] at hsplit
    icases hsplit.1 $$ Hs with ⟨S1, S2, S3⟩
    have hsk : (BtcLean.Shrincs.slice s (224 * r.toNat) (224 * r.toNat + 16)).length = 16 := by
      simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
    wp_apply HC _ (ofU8 (BtcLean.Shrincs.slice s (224 * r.toNat) (224 * r.toNat + 16))) ds
      (by simp [ofU8, hsk]) $$ [S2] as S2
    · iframe
    ihave Hs := hsplit.2 $$ [S1 S2 S3]
    · iframe
    wp_apply wpForsTreeAddr K layer tree keypair (W32 0) (r <<< W64 13 + BitVec.ofNat 32 D[r.toNat])
    rw [hleaf]
    wp_apply wpFRep marshaled H t pkSeed leafAdrs_ptr _ (DFrac.own 1) sk_ptr _ (DFrac.own 1) hsk
      $$ [Hr leafAdrs sk] as ⟨Hr, Ha, Hsk⟩
    · iframe
    wp_auto
    set AU := BtcLean.Shrincs.slice s (224 * r.toNat + 16) (224 * r.toNat + 224) with hAU
    set parent : Nat → Nat → BtcLean.Shrincs.Address :=
      fun h j => .forsTree layer.toNat tree.toNat keypair.toNat h j with hparent
    set node0 := BtcLean.Shrincs.hashF pkSeed
      (.forsTree layer.toNat tree.toNat keypair.toNat 0 leafN)
      (BtcLean.Shrincs.slice s (224 * r.toNat) (224 * r.toNat + 16)) with hnode0
    have hn0 : node0.length = 16 := BtcLean.Shrincs.hashF_length ..
    set climb := fun k => BtcLean.Shrincs.merkleAuthRoot pkSeed parent leafN AU node0 k
      with hclimb
    ihave JH : iprop(∃ (q jv : w32),
        "qi" ∷ «$range_i_ptr» ↦ q ∗ "j" ∷ j_ptr ↦ jv ∗
        "x" ∷ x_ptr ↦ (array.mk 16 (ofU8 (climb q.toNat)) : GoArray w8 16) ∗
        "Hr" ∷ hasherRep marshaled t pkSeed ∗
        "%Hq" ∷ ⌜q.toNat ≤ 13⌝) $$ [«$range_i» j x Hr]
    · iexists _, _
      iframe
      rw [show (zero_val w32 : w32).toNat = 0 from rfl]
      simp only [hclimb, BtcLean.Shrincs.merkleAuthRoot, List.range_zero, List.foldl_nil]
      iframe
      ipureintro; omega
    wp_for JH
    by_cases hqlt : uint.Z q < uint.Z (W32 13)
    · have hq : q.toNat < 13 := by simpa [uint.Z] using hqlt
      simp only [hqlt, _root_.decide_true, ↓reduceIte]
      wp_auto
      have hq1 : (q + W32 1).toNat = q.toNat + 1 := by
        rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]; omega
      have hshq : ((r <<< W64 13 + BitVec.ofNat 32 D[r.toNat]) >>>
          W64 (uint.Z (q + W32 1))).toNat = leafN >>> (q.toNat + 1) := by
        rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, hleaf]
        congr 1
        simp only [uint.Z, hq1, W64, BitVec.toNat_ofInt]
        omega
      wp_apply wpForsTreeAddr K layer tree keypair (q + W32 1)
        ((r <<< W64 13 + BitVec.ofNat 32 D[r.toNat]) >>> W64 (uint.Z (q + W32 1)))
      rw [hq1, hshq]
      have hq2 : uint.Z ((q + W32 2) * W32 16) = ((16 * q.toNat + 32 : Nat) : Int) := by
        simp only [uint.Z, BitVec.toNat_mul, BitVec.toNat_add,
          show (W32 16 : w32).toNat = 16 from rfl, show (W32 2 : w32).toNat = 2 from rfl]
        rw [Nat.mod_eq_of_lt (by omega : q.toNat + 2 < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
        push_cast; ring
      rw [uint_succ_mul16 q (by omega), hq2]
      have hqlo := sint_W64_nat (16 * q.toNat + 16) (by omega)
      have hqhi := sint_W64_nat (16 * q.toNat + 32) (by omega)
      have hb3 : 0 ≤ sint.Z (W64 ((16 * q.toNat + 16 : Nat) : Int)) ∧
          sint.Z (W64 ((16 * q.toNat + 16 : Nat) : Int)) ≤
            sint.Z (W64 ((16 * q.toNat + 32 : Nat) : Int)) ∧
          sint.Z (W64 ((16 * q.toNat + 32 : Nat) : Int)) ≤
            sint.Z (sig.cap - W64 ((224 * r.toNat : Nat) : Int)) := by
        rw [hqlo, hqhi, hcap]; omega
      simp only [hb3, _root_.and_self, ↓reduceIte]
      rw [slice_slice _ _ _ _ _ (by rw [hlo', hqlo]; omega)]
      rw [show W64 ((224 * r.toNat : Nat) : Int) + W64 ((16 * q.toNat + 16 : Nat) : Int) =
          W64 ((224 * r.toNat + 16 * q.toNat + 16 : Nat) : Int) by
        apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
        push_cast; omega,
        show W64 ((224 * r.toNat : Nat) : Int) + W64 ((16 * q.toNat + 32 : Nat) : Int) =
          W64 ((224 * r.toNat + 16 * q.toNat + 32 : Nat) : Int) by
        apply BitVec.eq_of_toNat_eq; simp only [W64, BitVec.toNat_add, BitVec.toNat_ofInt]
        push_cast; omega]
      have hsplit2 := ownSlice_slice (GF := GF) (V := w8)
        (W64 ((224 * r.toNat + 16 * q.toNat + 16 : Nat) : Int))
        (W64 ((224 * r.toNat + 16 * q.toNat + 32 : Nat) : Int)) sig ds (ofU8 s)
        ⟨by rw [sint_W64_nat _ (by omega)]; omega, by
          rw [sint_W64_nat _ (by omega), sint_W64_nat _ (by omega)]; omega, by
          rw [sint_W64_nat _ (by omega)]; omega⟩
      rw [sint_nat_W64_nat _ (by omega), sint_nat_W64_nat _ (by omega), subslice_ofU8] at hsplit2
      icases hsplit2.1 $$ Hs with ⟨T1, T2, T3⟩
      set sib := BtcLean.Shrincs.slice s (224 * r.toNat + 16 * q.toNat + 16)
        (224 * r.toNat + 16 * q.toNat + 32) with hsibv
      have hsib : sib.length = 16 := by
        simp only [hsibv, BtcLean.Shrincs.slice, List.length_take, List.length_drop, hs]; omega
      wp_apply HC _ (ofU8 sib) ds (by simp [ofU8, hsib]) $$ [T2] as T2
      · iframe
      ihave Hs := hsplit2.2 $$ [T1 T2 T3]
      · iframe
      have hrw : (W64 (uint.Z q)).toNat = q.toNat := by
        simp only [uint.Z, W64, BitVec.toNat_ofInt]; omega
      have hbit := bit_u32 (r <<< W64 13 + BitVec.ofNat 32 D[r.toNat]) (W64 (uint.Z q))
      rw [hrw, hleaf] at hbit
      have hlen_q : (climb q.toNat).length = 16 :=
        merkleAuthRoot_length _ _ _ _ _ _ hn0
      have hstep := merkleAuthRoot_succ pkSeed parent leafN AU node0 q.toNat
      have hsibeq : BtcLean.Shrincs.slice AU (q.toNat * 16) ((q.toNat + 1) * 16) = sib := by
        rw [hAU, slice_slice_spec _ _ _ _ _ (by omega), hsibv]
        congr 1 <;> ring
      rw [hsibeq] at hstep
      by_cases hbc : (leafN >>> q.toNat) % 2 = 1
      · simp only [hbit.mpr hbc, _root_.decide_true]
        wp_auto
        wp_apply wpH2Rep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) sibling_ptr x_ptr _ _
          (DFrac.own 1) (DFrac.own 1) hsib hlen_q $$ [Hr adrs sibling x] as ⟨Hr, Ha, Hsib, Hx⟩
        · iframe
        wp_auto
        rw [show BtcLean.Shrincs.hashH pkSeed
            (BtcLean.Shrincs.Address.forsTree layer.toNat tree.toNat keypair.toNat (q.toNat + 1)
              (leafN >>> (q.toNat + 1))) (sib ++ climb q.toNat) =
            climb (q.toNat + 1) by
              rw [hclimb]; dsimp only; rw [hstep]; simp only [hbc, ↓reduceIte, hparent]]
        wp_for_post
        iframe
        iexists (q + W32 1), q
        rw [hq1]
        iframe
        ipureintro; omega
      · simp only [show ¬ ((r <<< W64 13 + BitVec.ofNat 32 D[r.toNat]) >>> W64 (uint.Z q) &&&
            W32 1 = W32 1) from fun h => hbc (hbit.mp h), decide_false]
        wp_auto
        wp_apply wpH2Rep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) x_ptr sibling_ptr _ _
          (DFrac.own 1) (DFrac.own 1) hlen_q hsib $$ [Hr adrs sibling x] as ⟨Hr, Ha, Hx, Hsib⟩
        · iframe
        wp_auto
        rw [show BtcLean.Shrincs.hashH pkSeed
            (BtcLean.Shrincs.Address.forsTree layer.toNat tree.toNat keypair.toNat (q.toNat + 1)
              (leafN >>> (q.toNat + 1))) (climb q.toNat ++ sib) =
            climb (q.toNat + 1) by
              rw [hclimb]; dsimp only; rw [hstep]; simp only [hbc, ↓reduceIte, hparent]]
        wp_for_post
        iframe
        iexists (q + W32 1), q
        rw [hq1]
        iframe
        ipureintro; omega
    have hq : q.toNat = 13 := by
      have : ¬ q.toNat < 13 := by simpa [uint.Z] using hqlt
      omega
    simp only [hqlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    rw [uint_mul16 r (by omega)]
    have hlo2 := sint_W64_nat (16 * r.toNat) (by omega)
    have h160 : sint.Z (W64 160) = 160 := rfl
    have hb4 : 0 ≤ sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ∧
        sint.Z (W64 ((16 * r.toNat : Nat) : Int)) ≤ sint.Z (W64 160) ∧
        sint.Z (W64 160) ≤ 160 := by
      rw [hlo2, h160]; omega
    simp only [hb4, _root_.and_self, ↓reduceIte]
    wp_auto
    have hrooteq : climb q.toNat = root r.toNat := by
      rw [hq, hclimb, hroot]
      simp only [forsTreeRoot, hparent, hnode0, hAU, hleafN]
      rw [show r.toNat * 224 = 224 * r.toNat by ring]
    rw [hrooteq]
    have hrootlen : ∀ i, (root i).length = 16 := fun i =>
      merkleAuthRoot_length _ _ _ _ _ _ (BtcLean.Shrincs.hashF_length ..)
    have hPall : ∀ p ∈ (List.range r.toNat).map root, p.length = 16 := by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, hi, rfl⟩
      exact hrootlen i
    have hBlen : (ofU8 (BtcLean.Shrincs.concat ((List.range r.toNat).map root)) ++
        List.replicate (160 - 16 * r.toNat) (W8 0)).length = 160 := by
      simp only [List.length_append, List.length_replicate, ofU8, List.length_map,
        BtcLean.Shrincs.concat_length_of_forall hPall, List.length_range]
      omega
    wp_apply wpCopyArrayInto roots_ptr 160 (16 * r.toNat) _ x_ptr 16 (ofU8 (root r.toNat))
      (DFrac.own 1) hBlen (by simp [ofU8, hrootlen]) (by omega) (by norm_num) $$ [roots x]
      as %n ⟨roots, x⟩
    · iframe
    rw [tips_step 160 _ hPall _ r.toNat (by omega) (by simp)]
    wp_for_post
    iframe
    iexists (r + W32 1), r
    have hr1 : (r + W32 1).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]; omega
    rw [hr1, List.range_succ, List.map_append, List.map_singleton]
    iframe
    ipureintro; omega
  have hr : r.toNat = 10 := by
    have : ¬ r.toNat < 10 := by simpa [uint.Z] using hlt
    omega
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  wp_apply wpForsRootsAddr K layer tree keypair
  rw [hr, show 160 - 16 * 10 = 0 from rfl, List.replicate_zero, List.append_nil]
  have hrootlen : ∀ i, (root i).length = 16 := fun i =>
    merkleAuthRoot_length _ _ _ _ _ _ (BtcLean.Shrincs.hashF_length ..)
  have hPall : ∀ p ∈ (List.range 10).map root, p.length = 16 := by
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    exact hrootlen i
  set T := BtcLean.Shrincs.concat ((List.range 10).map root) with hT
  have hTlen : T.length = 160 := by
    rw [hT, BtcLean.Shrincs.concat_length_of_forall hPall]; simp
  have hTo : (ofU8 T).length = 160 := by simp [ofU8, hTlen]
  have wt := array_window (V := w8) (GF := GF) roots_ptr 160 0 160 (ofU8 T)
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
    List.nil_append] at wt
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wt $$ roots with ⟨Hts, Htw⟩
  rw [List.take_of_length_le (by omega : (ofU8 T).length ≤ 160)]
  wp_apply wpTweakRep marshaled H t pkSeed adrs_ptr _ (DFrac.own 1) _ T (DFrac.own 1)
    (by omega) $$ [Hr adrs Hts] as ⟨Hr, Ha, Hts⟩
  · iframe
  have hspec : (BtcLean.Sha256.sha256 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++
      (BtcLean.Shrincs.Address.forsRoots layer.toNat tree.toNat keypair.toNat).toBytes ++
        T)).take 16 =
      BtcLean.Shrincs.forsPubkeyFromSig s dg pkSeed layer.toNat tree.toNat keypair.toNat := by
    rw [forsPubkeyFromSig_eq]; rfl
  rw [hspec]
  iapply HΦ
  iframe

end
end ShrincsGo
end Perennial
