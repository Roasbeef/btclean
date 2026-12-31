import Shrincs.Fxmss
import Shrincs.VerifyParts
import Shrincs.VerifyStateless
import Shrincs.MessageHash
import Shrincs.NewHasher
import Shrincs.StdBigEndian

/-!
  # Stateful verification

  `verifyStateful(msg, sig, ctx, pk)` checks the signature length, reads the
  leaf height from byte 0, `R` from bytes 1 to 17 and the big-endian leaf
  index from the `leafIndexSize(255 - height)` bytes after it, rejects an
  index too wide for the leaf depth and an FXMSS part of the wrong length,
  hashes the bound message `[0, len(ctx)] ‖ ctx ‖ pk.slRoot ‖ msg`, recovers
  the FXMSS root and compares it with `pk.sfRoot`. This module proves it
  returns the spec's `shrincsVerifyStateful` at the height in byte 0, on any
  signature slice. It passes the FXMSS recovery's hypotheses
  (`SliceToNodeContract`, `SliceToNodePtrContract`, `SliceToBytesContract
  512`) and `chainEndsState` through; with the WOTS+C chains now run by
  `chains`, no slice on this path has a `uint32` bound, so it no longer takes
  `SliceU32Semantics`.

  Checked claims:
  - `fromBytesBE_zeros_append`: leading zero bytes do not change a big-endian
    number, so the zero-padded `idxBytes` decodes to the index bytes' value.
  - `fromBytesBE_lt`: a big-endian number of `n` bytes is below `256 ^ n`.
  - `shrincsVerifyStateful_eq`: the spec's stateful verification, for a
    signature of allowed length, in the order Go checks it.
  - `wpVerifyStateful`: `verifyStateful` returns `shrincsVerifyStateful`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- Leading zero bytes do not change a big-endian number. -/
theorem fromBytesBE_zeros_append (k : Nat) (x : List UInt8) :
    BtcLean.Shrincs.fromBytesBE (List.replicate k 0 ++ x) = BtcLean.Shrincs.fromBytesBE x := by
  unfold BtcLean.Shrincs.fromBytesBE
  rw [List.foldl_append]
  have hz : ∀ k, List.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0
      (List.replicate k 0) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ] using ih
  rw [hz]

/-- A big-endian number of `x.length` bytes is below `256 ^ x.length`. -/
theorem fromBytesBE_lt (x : List UInt8) :
    BtcLean.Shrincs.fromBytesBE x < 256 ^ x.length := by
  unfold BtcLean.Shrincs.fromBytesBE
  suffices h : ∀ acc, List.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) acc x <
      (acc + 1) * 256 ^ x.length by simpa using h 0
  induction x with
  | nil => intro acc; simp
  | cons b xs ih =>
    intro acc
    have hb : b.toNat < 256 := b.toNat_lt
    calc List.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) acc (b :: xs)
        < (acc * 256 + b.toNat + 1) * 256 ^ xs.length := ih _
      _ ≤ (acc + 1) * 256 ^ (b :: xs).length := by
        rw [List.length_cons, pow_succ]
        have : acc * 256 + b.toNat + 1 ≤ (acc + 1) * 256 := by omega
        calc (acc * 256 + b.toNat + 1) * 256 ^ xs.length
            ≤ ((acc + 1) * 256) * 256 ^ xs.length := Nat.mul_le_mul_right _ this
          _ = (acc + 1) * (256 ^ xs.length * 256) := by ring

/-- For a signature of 548 to 4615 bytes with first byte `b`, the spec's
stateful verification, at the height in byte 0, reads the leaf index from the
`(min d 32 + 7) / 8` bytes after byte 17, where `d = 255 - b`; is `false`
when `d < 32` and the index is at least `2 ^ d`, or when the rest has a length
other than `514 + 16 d`; and is otherwise whether the FXMSS root recovery on
the rest succeeds and its root equals `sfRoot`. -/
theorem shrincsVerifyStateful_eq (m s c pkSeed slRoot sfRoot : List UInt8) (b : UInt8)
    (hb : s.headD 0 = b) (hlen : 548 ≤ s.length ∧ s.length ≤ 4615) :
    BtcLean.Shrincs.shrincsVerifyStateful m s c pkSeed slRoot sfRoot (s.headD 0).toNat =
      (if 255 - b.toNat < 32 ∧ 2 ^ (255 - b.toNat) ≤ BtcLean.Shrincs.fromBytesBE
          (BtcLean.Shrincs.slice s 17 (17 + (min (255 - b.toNat) 32 + 7) / 8)) then false
       else if (s.drop (17 + (min (255 - b.toNat) 32 + 7) / 8)).length ≠
          514 + (255 - b.toNat) * 16 then false
       else
         (BtcLean.Shrincs.fxmssPubkeyFromSig (BtcLean.Shrincs.fromBytesBE
             (BtcLean.Shrincs.slice s 17 (17 + (min (255 - b.toNat) 32 + 7) / 8))) b.toNat
             (s.drop (17 + (min (255 - b.toNat) 32 + 7) / 8))
             (BtcLean.Shrincs.hMsgSf (BtcLean.Shrincs.slice s 1 17) pkSeed sfRoot b.toNat
               (BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice s 17
                 (17 + (min (255 - b.toNat) 32 + 7) / 8)))
               (BtcLean.Shrincs.contextPrefix c ++ slRoot ++ m)) pkSeed).isSome &&
         ((BtcLean.Shrincs.fxmssPubkeyFromSig (BtcLean.Shrincs.fromBytesBE
             (BtcLean.Shrincs.slice s 17 (17 + (min (255 - b.toNat) 32 + 7) / 8))) b.toNat
             (s.drop (17 + (min (255 - b.toNat) 32 + 7) / 8))
             (BtcLean.Shrincs.hMsgSf (BtcLean.Shrincs.slice s 1 17) pkSeed sfRoot b.toNat
               (BtcLean.Shrincs.fromBytesBE (BtcLean.Shrincs.slice s 17
                 (17 + (min (255 - b.toNat) 32 + 7) / 8)))
               (BtcLean.Shrincs.contextPrefix c ++ slRoot ++ m)) pkSeed).getD
           (List.replicate 16 0) == sfRoot)) := by
  have hmin : BtcLean.Shrincs.shrincsSfSignatureSizeMin = 548 := by decide
  have hmax : BtcLean.Shrincs.shrincsSfSignatureSizeMax = 4615 := by decide
  have hc : BtcLean.Shrincs.wotsCChainsSize = 512 := by decide
  have hsize : BtcLean.Shrincs.leafIndexSize (255 - b.toNat) =
      (min (255 - b.toNat) 32 + 7) / 8 := rfl
  have hh : BtcLean.Shrincs.fxmssHeight = 255 := rfl
  have hi : BtcLean.Shrincs.fxmssIndexBits = 32 := rfl
  simp only [BtcLean.Shrincs.shrincsVerifyStateful, hmin, hmax, hlen, hb, hsize, hc, hh, hi,
    _root_.and_self, not_true_eq_false, ↓reduceIte, ge_iff_le, Nat.reduceAdd]
  split_ifs
  · rfl
  · rfl
  · split <;> simp_all

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`verifyStateful` is the spec's stateful SHRINCS verification.** For a
message, signature and context slice holding `m`, `s` and `c`, and a public key
whose fields hold `pkSeed`, a 16-byte `slRoot` and `sfRoot`, with `chainEnds`
holding 35 fifteens, `verifyStateful(msg, sig, ctx, pk)` returns
`shrincsVerifyStateful m s c pkSeed slRoot sfRoot` at the height in the
signature's first byte (`0` for an empty signature) and gives every input back.
The message, context and key are held at one valid fraction `dq`, which the
four-slice message the hash reads is built at. -/
theorem wpVerifyStateful (H : HasherHyps (GF := GF) marshaledSha256) (M : Sha256MarshalCode)
    (HC : SliceToNodeContract (GF := GF)) (HP : SliceToNodePtrContract (GF := GF))
    (HA : SliceToBytesContract (GF := GF) 512) (HE : ArrayEqSemantics)
    (msg sig ctx : GoSlice) (m s c : List UInt8) (ds dq : DFrac) (hdq : ✓ dq) (pk : Loc)
    (pkSeed slRoot sfRoot : List UInt8) (hsl : slRoot.length = 16) :
    {{ (sha256Pkg ∗ chainEndsState ∗ msg ↦*{dq} ofU8 m ∗ sig ↦*{ds} ofU8 s ∗ ctx ↦*{dq} ofU8 c ∗
        pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot : IProp GF) }}
      (App (App (App (App (Val (@! verifyStateful)) (Val #msg)) (Val #sig)) (Val #ctx))
        (Val #pk))
    {{ RET #(BtcLean.Shrincs.shrincsVerifyStateful m s c pkSeed slRoot sfRoot
          (s.headD 0).toNat);
        msg ↦*{dq} ofU8 m ∗ sig ↦*{ds} ofU8 s ∗ ctx ↦*{dq} ofU8 c ∗
        pk ↦{dq} publicKeyOf pkSeed slRoot sfRoot }} := by
  have K := H.code
  have := K.hasher_type; have := K.node_type; have := K.address_type; have := K.publicKey_type
  have := K.verifyStateful_unfold; have := K.bigEndian_type
  wp_start as ⟨#Hce, Hm, Hs, Hc, Hpk⟩
  ihave %Hsl := ownSlice_len $$ Hs
  ihave %Hsw := ownSlice_wf $$ Hs
  wp_auto
  have hslen : s.length = (sint.Z sig.len).toNat := by simpa [ofU8] using Hsl.1
  have hmin : BtcLean.Shrincs.shrincsSfSignatureSizeMin = 548 := by decide
  have hmax : BtcLean.Shrincs.shrincsSfSignatureSizeMax = 4615 := by decide
  have h548 : sint.Z (W64 548) = 548 := rfl
  have h4615 : sint.Z (W64 4615) = 4615 := rfl
  by_cases hlo : sint.Z sig.len < sint.Z (W64 548)
  · simp only [hlo, _root_.decide_true]
    wp_auto
    have hv : BtcLean.Shrincs.shrincsVerifyStateful m s c pkSeed slRoot sfRoot
        (s.headD 0).toNat = false := by
      have hn : ¬(548 ≤ s.length ∧ s.length ≤ 4615) := by omega
      simp only [BtcLean.Shrincs.shrincsVerifyStateful, hmin, hmax, hn, not_false_eq_true,
        ↓reduceIte]
    rw [hv]
    iapply HΦ; iframe
  simp only [hlo]
  wp_auto
  by_cases hhi : sint.Z (W64 4615) < sint.Z sig.len
  · simp only [hhi, _root_.decide_true]
    wp_auto
    have hv : BtcLean.Shrincs.shrincsVerifyStateful m s c pkSeed slRoot sfRoot
        (s.headD 0).toNat = false := by
      have hn : ¬(548 ≤ s.length ∧ s.length ≤ 4615) := by omega
      simp only [BtcLean.Shrincs.shrincsVerifyStateful, hmin, hmax, hn, not_false_eq_true,
        ↓reduceIte]
    rw [hv]
    iapply HΦ; iframe
  simp only [hhi]
  wp_auto
  have hlenZ : 548 ≤ sint.Z sig.len ∧ sint.Z sig.len ≤ 4615 := by omega
  obtain ⟨b, rest, rfl⟩ : ∃ b rest, s = b :: rest := by
    match s, hslen with
    | b :: rest, _ => exact ⟨b, rest, rfl⟩
    | [], h => simp at h; omega
  have hrl : rest.length + 1 = (sint.Z sig.len).toNat := by simpa using hslen
  have hlenok : 548 ≤ (b :: rest).length ∧ (b :: rest).length ≤ 4615 := by
    simp only [List.length_cons]; omega
  rw [shrincsVerifyStateful_eq m (b :: rest) c pkSeed slRoot sfRoot b rfl hlenok]
  set d := 255 - b.toNat with hdd
  set k := (min d 32 + 7) / 8 with hk
  have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sig.len := by
    rw [show sint.Z (W64 0) = 0 from rfl]; omega
  simp only [hb0, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index sig (sint.Z (W64 0)) _ ds b.toBitVec hb0.1 $$ [Hs] with Hs
  · iframe; ipureintro; rfl
  set height : w8 := b.toBitVec with hheight
  have hdepth : (W8 255 - height).toNat = 255 - b.toNat := by
    have : height.toNat = b.toNat := rfl
    have hb : b.toNat < 256 := b.toNat_lt
    rw [BitVec.toNat_sub]
    simp only [this, show (W8 255).toNat = 255 from rfl]
    omega
  have hk4 : k ≤ 4 := by omega
  wp_apply wpLeafIndexSize K (W8 255 - height)
  rw [hdepth, ← hdd, ← hk]
  have h1 : sint.Z (W64 1) = 1 := rfl
  have h17 : sint.Z (W64 17) = 17 := rfl
  have hb1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z (W64 17) ∧
      sint.Z (W64 17) ≤ sint.Z sig.cap := by
    rw [h1, h17]; omega
  simp only [hb1, _root_.and_self, ↓reduceIte]
  have hsplit := ownSlice_slice (GF := GF) (V := w8) (W64 1) (W64 17) sig ds (ofU8 (b :: rest))
    ⟨by rw [h1]; omega, by rw [h1, h17]; omega, by rw [h17]; omega⟩
  rw [show sint.nat (W64 1) = 1 from rfl, show sint.nat (W64 17) = 17 from rfl,
    subslice_ofU8] at hsplit
  icases hsplit.1 $$ Hs with ⟨S1, S2, S3⟩
  have hr16 : (BtcLean.Shrincs.slice (b :: rest) 1 17).length = 16 := by
    simp only [BtcLean.Shrincs.slice, List.length_take, List.length_drop, List.length_cons]
    omega
  wp_apply HC _ (ofU8 (BtcLean.Shrincs.slice (b :: rest) 1 17)) ds (by simp [ofU8, hr16])
    $$ [S2] as S2
  · iframe
  ihave Hs := hsplit.2 $$ [S1 S2 S3]
  · iframe
  have hsub : W64 8 - W64 (k : Int) = W64 ((8 - k : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq; simp [W64]; omega
  have h8k : sint.Z (W64 ((8 - k : Nat) : Int)) = ((8 - k : Nat) : Int) := by
    have : ((8 - k : Nat) : Int) < 2 ^ 63 := by omega
    word
  have h8 : sint.Z (W64 8) = 8 := rfl
  have hbd : 0 ≤ sint.Z (W64 ((8 - k : Nat) : Int)) ∧ sint.Z (W64 ((8 - k : Nat) : Int)) ≤
      sint.Z (W64 8) ∧ sint.Z (W64 8) ≤ 8 := by
    rw [h8k, h8]; omega
  rw [hsub]
  simp only [hbd, _root_.and_self, ↓reduceIte]
  wp_auto
  have hadd : W64 17 + W64 (k : Int) = W64 ((17 + k : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq; simp [W64]; omega
  have h17k : sint.Z (W64 ((17 + k : Nat) : Int)) = ((17 + k : Nat) : Int) := by
    have : ((17 + k : Nat) : Int) < 2 ^ 63 := by omega
    word
  have hbs : 0 ≤ sint.Z (W64 17) ∧ sint.Z (W64 17) ≤ sint.Z (W64 ((17 + k : Nat) : Int)) ∧
      sint.Z (W64 ((17 + k : Nat) : Int)) ≤ sint.Z sig.cap := by
    rw [h17, h17k]; omega
  rw [hadd]
  simp only [hbs, _root_.and_self, ↓reduceIte]
  have hsplitI := ownSlice_slice (GF := GF) (V := w8) (W64 17) (W64 ((17 + k : Nat) : Int)) sig
    ds (ofU8 (b :: rest)) ⟨by rw [h17]; omega, by rw [h17, h17k]; omega, by rw [h17k]; omega⟩
  rw [show sint.nat (W64 17) = 17 from rfl, show sint.nat (W64 ((17 + k : Nat) : Int)) = 17 + k by
    simp only [sint.nat, h17k]; omega, subslice_ofU8] at hsplitI
  icases hsplitI.1 $$ Hs with ⟨I1, I2, I3⟩
  have wl := array_window (V := w8) (GF := GF) idxBytes_ptr 8 (8 - k) 8 (List.replicate 8 (W8 0))
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat] at wl
  rw [h8k]
  rw [show (zero_val (GoArray w8 8)) = array.mk 8 (List.replicate 8 (W8 0)) from rfl]
  icases wl $$ idxBytes with ⟨Hls, Hlw⟩
  wp_auto
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hls I2] as %nc ⟨%Hnc, Hls, I2⟩
  · iframe
  set IB := BtcLean.Shrincs.slice (b :: rest) 17 (17 + k) with hIB
  have hIBl : IB.length = k := by
    simp only [hIB, BtcLean.Shrincs.slice, List.length_take, List.length_drop, List.length_cons]
    omega
  have hcp : List.take
      (List.take (8 - (8 - k)) (List.drop (8 - k) (List.replicate 8 (W8 0)))).length
      (ofU8 IB) ++ List.drop (ofU8 IB).length
        (List.take (8 - (8 - k)) (List.drop (8 - k) (List.replicate 8 (W8 0)))) = ofU8 IB := by
    have : (ofU8 IB).length = k := by simp [ofU8, hIBl]
    rw [List.take_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega),
      List.append_nil]
  rw [hcp]
  ihave Hidx := Hlw $$ %(ofU8 IB) %(by simp [ofU8, hIBl]; omega) Hls
  ihave Hs := hsplitI.2 $$ [I1 I2 I3]
  · iframe
  ihave #Hle := bigEndian_global (GF := GF) (zero_val _) K.bigEndian_nonnull
  wp_method_call
  wp_auto
  set TB := List.take (8 - k) (List.replicate 8 (W8 0)) ++ ofU8 IB ++
    List.drop 8 (List.replicate 8 (W8 0)) with hTB
  have hTB8 : TB.length = 8 := by simp [hTB, ofU8, hIBl]; omega
  have wt := array_window (V := w8) (GF := GF) idxBytes_ptr 8 0 8 TB (DFrac.own 1) (by omega)
    (by omega) (by norm_num)
  rw [show (TB.drop 0).take (8 - 0) = TB ++ [] by simp [hTB8]] at wt
  simp only [Nat.cast_ofNat, Nat.cast_zero] at wt
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wt $$ Hidx with ⟨Hts, Htw⟩
  wp_apply wpUint64 (GF := GF) (zero_val _) _ TB [] (DFrac.own 1) hTB8 $$ [Hts] as Hts
  · iframe
  set IDX := BtcLean.Shrincs.fromBytesBE IB with hIDX
  have hTBv : BtcLean.Shrincs.fromBytesBE (toU8 TB) = IDX := by
    simp only [hTB, TxscriptCrypto.toU8_append, TxscriptCrypto.toU8_ofU8,
      List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil,
      List.take_replicate]
    rw [show toU8 (List.replicate (min (8 - k) 8) (W8 0)) = List.replicate (min (8 - k) 8) 0 by
      simp [toU8], fromBytesBE_zeros_append]
  have hIDX32 : IDX < 2 ^ 32 := by
    have h1 := fromBytesBE_lt IB
    rw [hIBl] at h1
    have : 256 ^ k ≤ 2 ^ 32 := by
      rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hIDX64 : IDX < 2 ^ 64 := by omega
  rw [hTBv]
  have hdn : uint.Z (W8 255 - height) = (d : Int) := by
    simp only [uint.Z, hdepth, hdd]
  have h32 : uint.Z (W8 32) = 32 := rfl
  have hshift : (BitVec.ofNat 64 IDX >>> W64 (uint.Z (W8 255 - height)) = W64 0) ↔
      IDX < 2 ^ d := by
    rw [← BitVec.toNat_inj, shiftRight_u64, hdn]
    have hd64 : (W64 (d : Int)).toNat = d := by
      simp only [W64, BitVec.toNat_ofInt]; omega
    rw [hd64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hIDX64, Nat.shiftRight_eq_div_pow,
      show (W64 0).toNat = 0 from rfl, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos d)]
  by_cases hbad : d < 32 ∧ 2 ^ d ≤ IDX
  · have hd : uint.Z (W8 255 - height) < uint.Z (W8 32) := by rw [hdn, h32]; omega
    simp only [hd, _root_.decide_true]
    wp_auto
    simp only [hshift, show ¬ IDX < 2 ^ d by omega, decide_false, Bool.not_false]
    wp_auto
    simp only [hbad, _root_.and_self, ↓reduceIte]
    iapply HΦ; iframe
  by_cases hd : uint.Z (W8 255 - height) < uint.Z (W8 32)
  on_goal 1 =>
    simp only [hd, _root_.decide_true]
    wp_auto
    simp only [hshift.2 (by rw [hdn, h32] at hd; omega), _root_.decide_true, Bool.not_true]
    wp_auto
  on_goal 2 =>
    simp only [hd, decide_false]
    wp_auto
  all_goals
    simp only [hbad, ↓reduceIte]
    rw [hadd]
    have hbf : 0 ≤ sint.Z (W64 ((17 + k : Nat) : Int)) ∧ sint.Z (W64 ((17 + k : Nat) : Int)) ≤
        sint.Z sig.len ∧ sint.Z sig.len ≤ sint.Z sig.cap := by
      rw [h17k]; omega
    simp only [hbf, _root_.and_self, ↓reduceIte]
    wp_auto
    have hsl' : sig.len = W64 ((rest.length + 1 : Nat) : Int) := by
      apply BitVec.eq_of_toInt_eq
      have h2 : sint.Z (W64 ((rest.length + 1 : Nat) : Int)) = ((rest.length + 1 : Nat) : Int) := by
        have : ((rest.length + 1 : Nat) : Int) < 2 ^ 63 := by omega
        word
      have h3 : sint.Z sig.len = ((rest.length + 1 : Nat) : Int) := by omega
      exact h3.trans h2.symm
    have hfl : (sig.len - W64 ((17 + k : Nat) : Int) = W64 514 + W64 (uint.Z (W8 255 - height)) *
        W64 16) ↔ ((b :: rest).drop (17 + k)).length = 514 + d * 16 := by
      have hA : W64 ((rest.length + 1 : Nat) : Int) - W64 ((17 + k : Nat) : Int) =
          W64 ((rest.length + 1 - (17 + k) : Nat) : Int) := by
        apply BitVec.eq_of_toNat_eq; simp [W64]; omega
      have hB : W64 514 + W64 (d : Int) * W64 16 = W64 ((514 + d * 16 : Nat) : Int) := by
        apply BitVec.eq_of_toNat_eq; simp [W64]; omega
      have hz : ∀ n : Nat, n < 2 ^ 63 → sint.Z (W64 (n : Int)) = (n : Int) := by
        intro n hn
        have : (n : Int) < 2 ^ 63 := by omega
        word
      rw [hsl', hdn, hA, hB, List.length_drop, List.length_cons]
      constructor
      · intro h
        have := congrArg sint.Z h
        rw [hz _ (by omega), hz _ (by omega)] at this
        omega
      · intro h
        rw [h]
    by_cases hfx : ((b :: rest).drop (17 + k)).length = 514 + d * 16
    swap
    · simp only [hfl, hfx, decide_false, Bool.not_false]
      wp_auto
      simp only [hfx, ne_eq, not_false_eq_true, ↓reduceIte]
      iapply HΦ; iframe
    simp only [hfl, hfx, _root_.decide_true, Bool.not_true, ne_eq, not_true_eq_false, ↓reduceIte]
    wp_auto
    wp_apply wpContextPrefix K ctx as %cp Hcp
    imod ownSlice_update_to_dfrac dq _ _ hdq $$ Hcp with Hcp
    have hf := (publicKey_fields K pk (publicKeyOf pkSeed slRoot sfRoot) dq)
    rw [show (publicKeyOf pkSeed slRoot sfRoot).pkSeed' = array.mk 16 (ofU8 pkSeed) from rfl,
      show (publicKeyOf pkSeed slRoot sfRoot).slRoot' = array.mk 16 (ofU8 slRoot) from rfl,
      show (publicKeyOf pkSeed slRoot sfRoot).sfRoot' = array.mk 16 (ofU8 sfRoot) from rfl] at hf
    icases hf.1 $$ Hpk with ⟨Hpks, Hslr, Hsfr, %Hpknn⟩
    have wsl := array_window (V := w8) (GF := GF) (structFieldRef PublicKey go!"slRoot" pk) 16 0
      16 (ofU8 slRoot) dq (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
      List.nil_append] at wsl
    icases wsl $$ Hslr with ⟨Hsls, Hslw⟩
    rw [show sint.Z (W64 0) = 0 from rfl]
    wp_apply wp_slice_literal [cp, ctx,
      slice.mk (arrayIndexRef w8 0 (structFieldRef PublicKey go!"slRoot" pk)) (W64 16 - W64 0)
        (W64 16 - W64 0), msg]
    isplitr
    · ipureintro; rfl
    iintro %ms ⟨Hms, -⟩
    wp_auto
    have HF := hMsgSFContract_of (GF := GF) K H.sha H.generic H.record
    wp_apply HF r_ptr _ _ (BtcLean.Shrincs.slice (b :: rest) 1 17) pkSeed sfRoot (DFrac.own 1) dq
      dq height (BitVec.ofNat 64 IDX) _
      [cp, ctx, slice.mk (arrayIndexRef w8 0 (structFieldRef PublicKey go!"slRoot" pk))
        (W64 16 - W64 0) (W64 16 - W64 0), msg]
      [[W8 0, W8 (sint.Z ctx.len)], ofU8 c, List.take 16 (ofU8 slRoot), ofU8 m] (DFrac.own 1) dq
      rfl $$ [r Hpks Hsfr Hms Hcp Hc Hsls Hm] as ⟨r, Hpks, Hsfr, Hms, Hlist⟩
    · iframe
      simp only [List.zip_cons_cons, List.zip_nil_right]
      iframe
      iapply BigSepL.bigSepL_nil.2
      itrivial
    wp_apply wpNewHasher K H.sha H.generic M _ pkSeed dq $$ [Hpkg Hpks] as %t ⟨Hpks, Hr⟩
    · iframe
    have hsplitF := ownSlice_slice (GF := GF) (V := w8) (W64 ((17 + k : Nat) : Int)) sig.len sig
      ds (ofU8 (b :: rest)) ⟨by rw [h17k]; omega, by rw [h17k]; omega, le_refl _⟩
    rw [show sint.nat (W64 ((17 + k : Nat) : Int)) = 17 + k by simp only [sint.nat, h17k]; omega,
      show sint.nat sig.len = rest.length + 1 by rw [hrl],
      subslice_ofU8] at hsplitF
    have hFS : BtcLean.Shrincs.slice (b :: rest) (17 + k) (rest.length + 1) =
        (b :: rest).drop (17 + k) := by
      simp only [BtcLean.Shrincs.slice]
      exact List.take_of_length_le (by simp)
    rw [hFS] at hsplitF
    icases hsplitF.1 $$ Hs with ⟨G1, G2, G3⟩
    set FS := (b :: rest).drop (17 + k) with hFSdef
    set DG := BtcLean.Shrincs.hMsgSf (BtcLean.Shrincs.slice (b :: rest) 1 17) pkSeed sfRoot
      height.toNat (BitVec.ofNat 64 IDX).toNat (TxscriptCrypto.toU8 [[W8 0, W8 (sint.Z ctx.len)],
        ofU8 c, List.take 16 (ofU8 slRoot), ofU8 m].flatten) with hDG
    have hDGl : DG.length = 32 := by
      simp [hDG, BtcLean.Shrincs.hMsgSf, BtcLean.Sha256.sha256_length]
    have hht : height.toNat = b.toNat := rfl
    wp_apply wpFxmssRootFromSig marshaledSha256 H HC HP HA t pkSeed (BitVec.ofNat 64 IDX) height _
      FS ds digest_ptr DG (DFrac.own 1) (by rw [hht]; omega) hDGl $$ [Hpkg Hr G2 digest]
      as ⟨Hr, G2, digest⟩
    · iframe; iexact Hce
    have hE := HE
    unfold ArrayEqSemantics at hE
    ihave Hs := hsplitF.2 $$ [G1 G2 G3]
    · iframe
    icases Hlist with ⟨Hcp, Hc, Hsls, Hm, -⟩
    ihave Hslr := Hslw $$ %(List.take 16 (ofU8 slRoot)) %(by simp [ofU8, hsl]) Hsls
    rw [List.take_append_drop]
    ihave %Hcl := ownSlice_len $$ Hc
    have hcl : sint.Z ctx.len = c.length := by
      have h1 : (ofU8 c).length = (sint.Z ctx.len).toNat := Hcl.1
      simp only [ofU8, List.length_map] at h1
      have h2 : 0 ≤ sint.Z ctx.len := Hcl.2
      omega
    have hidx : (BitVec.ofNat 64 IDX).toNat = IDX := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hIDX64]
    set P := BtcLean.Shrincs.fxmssPubkeyFromSig (BitVec.ofNat 64 IDX).toNat height.toNat FS DG
      pkSeed with hP
    have hPeq : BtcLean.Shrincs.fxmssPubkeyFromSig IDX b.toNat FS
        (BtcLean.Shrincs.hMsgSf (BtcLean.Shrincs.slice (b :: rest) 1 17) pkSeed sfRoot b.toNat IDX
          (BtcLean.Shrincs.contextPrefix c ++ slRoot ++ m)) pkSeed = P := by
      rw [hP, hDG, hidx, hht, boundMessage_eq _ c slRoot m hcl hsl, List.append_assoc]
    rw [hPeq]
    cases hsome : P.isSome
    · simp only [Bool.false_and]
      wp_auto
      ihave Hpk := hf.2 $$ [Hpks Hslr Hsfr]
      · iframe; ipureintro; exact Hpknn
      iapply HΦ
      iframe
    · simp only [Bool.true_and]
      wp_auto
      ihave Hpk := hf.2 $$ [Hpks Hslr Hsfr]
      · iframe; ipureintro; exact Hpknn
      rw [node_eq_decide]
      iapply HΦ
      iframe

end
end ShrincsGo
end Perennial
