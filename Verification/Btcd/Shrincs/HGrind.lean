import Shrincs.HasherRep

/-!
  # `H_grind`

  `(*hasher).hGrind(adrs, digest, counter)` fills the hasher's buffer with
  the first 10 bytes of the address, the 32-byte digest, 8 zero bytes and the
  big-endian counter, and calls `finish(52)`. This module proves it equal to
  the spec's `hGrind`, with three window lemmas for the buffer writes: a copy
  from a prefix of an array, `clear` of a window, and `PutUint16` at an
  offset.

  Checked claims:
  - `wpCopyPrefixInto`: copying the first `k` bytes of an array into a window
    of another overwrites `k` bytes of the window.
  - `wpClearWindow`: `clear(a[lo:hi])` zeroes those bytes of `a`.
  - `wpPutUint16Tail`: `PutUint16(a[lo:], v)` overwrites `a[lo:lo+2]` with the
    big-endian bytes of `v`.
  - `wpHGrind`, `wpHGrindRep`: `hGrind` returns the spec's `hGrind`.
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

/-- Copying the first `k` bytes of a `K`-byte array `s` into the window
`l[lo:]` of an `n`-byte array, with `lo + k ≤ n`, overwrites bytes `lo` to
`lo + k` of `l` with `S.take k` and gives `s` back. -/
theorem wpCopyPrefixInto (l : Loc) (n lo : Nat) (B : List w8) (s : Loc) (K k : Nat)
    (S : List w8) (ds : DFrac) (hB : B.length = n) (hS : S.length = K) (hk : k ≤ K)
    (hfit : lo + k ≤ n) (hn : n < 2 ^ 63) (hK : K < 2 ^ 63) :
    {{ (l ↦ (array.mk (n : Int) B : GoArray w8 n) ∗
        s ↦{ds} (array.mk (K : Int) S : GoArray w8 K) : IProp GF) }}
      (App (App (Val #(functions go.copy [go.byte.SliceType]))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 (lo : Int))) l)
          (W64 (n : Int) - W64 (lo : Int)) (W64 (n : Int) - W64 (lo : Int)))))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) s)
          (W64 (k : Int) - W64 0) (W64 (K : Int) - W64 0))))
    {{ (r : w64), RET #r; l ↦ (array.mk (n : Int) (B.take lo ++ S.take k ++ B.drop (lo + k)) :
          GoArray w8 n) ∗ s ↦{ds} (array.mk (K : Int) S : GoArray w8 K) }} := by
  iintro %Φ ⟨Hl, Hs⟩ HΦ
  have wl := array_window (V := w8) (GF := GF) l n lo n B (DFrac.own 1) (by omega) le_rfl hn
  have ws := array_window (V := w8) (GF := GF) s K 0 k S ds (by omega) hk (by omega)
  have hlo : sint.Z (W64 (lo : Int)) = (lo : Int) := by
    have : (lo : Int) < 2 ^ 63 := by omega
    word
  rw [hlo, show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl,
    show (W64 0 : w64) = W64 ((0 : Nat) : Int) from rfl]
  icases wl $$ Hl with ⟨Hls, Hlw⟩
  icases ws $$ Hs with ⟨Hss, Hsw⟩
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hls Hss] as %r ⟨%Hr, Hls, Hss⟩
  · iframe
  have h1 : ((B.drop lo).take (n - lo)).length = n - lo := by simp; omega
  have h2 : (S.drop 0).take (k - 0) = S.take k := by simp
  rw [h2]
  have hk' : (S.take k).length = k := by simp; omega
  have h3 : List.take ((B.drop lo).take (n - lo)).length (S.take k) ++
      List.drop (S.take k).length ((B.drop lo).take (n - lo)) =
      S.take k ++ B.drop (lo + k) := by
    rw [h1, List.take_of_length_le (l := S.take k) (by omega), hk', List.drop_take,
      List.drop_drop, List.take_of_length_le (l := List.drop (lo + k) B) (by simp; omega)]
  rw [h3]
  ihave Hl := Hlw $$ %_ %(by simp; omega) Hls
  ihave Hs := Hsw $$ %_ %hk' Hss
  rw [show List.take 0 S ++ S.take k ++ List.drop k S = S by simp]
  have h4 : List.take lo B ++ (S.take k ++ List.drop (lo + k) B) ++ List.drop n B =
      List.take lo B ++ S.take k ++ List.drop (lo + k) B := by
    rw [show List.drop n B = [] from List.drop_of_length_le (by omega)]; simp
  rw [h4]
  iapply HΦ
  iframe

/-- `clear(a[lo:hi])` on an `n`-byte array zeroes bytes `lo` to `hi`. -/
theorem wpClearWindow (l : Loc) (n lo hi : Nat) (B : List w8) (hB : B.length = n)
    (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : n < 2 ^ 63) :
    {{ (l ↦ (array.mk (n : Int) B : GoArray w8 n) : IProp GF) }}
      (App (Val #(functions go.clear [go.byte.SliceType]))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 (lo : Int))) l)
          (W64 (hi : Int) - W64 (lo : Int)) (W64 (n : Int) - W64 (lo : Int)))))
    {{ RET #(); l ↦ (array.mk (n : Int)
        (B.take lo ++ List.replicate (hi - lo) (W8 0) ++ B.drop hi) : GoArray w8 n) }} := by
  iintro %Φ Hl HΦ
  have wl := array_window (V := w8) (GF := GF) l n lo hi B (DFrac.own 1) hlo hhi hn
  have hlo' : sint.Z (W64 (lo : Int)) = (lo : Int) := by
    have : (lo : Int) < 2 ^ 63 := by omega
    word
  rw [hlo']
  icases wl $$ Hl with ⟨Hls, Hlw⟩
  wp_apply wp_slice_clear (V := w8) _ _ $$ [Hls] as Hls
  · iframe
  have h1 : ((B.drop lo).take (hi - lo)).length = hi - lo := by simp; omega
  rw [h1]
  ihave Hl := Hlw $$ %_ %(by simp) Hls
  iapply HΦ
  rw [show (zero_val w8 : w8) = W8 0 from rfl]
  iframe

/-- `PutUint16(a[lo:], v)` of a `bigEndian` value on an `n`-byte array, with
`lo + 2 ≤ n`, overwrites bytes `lo` and `lo + 1` with the big-endian bytes of
`v`. -/
theorem wpPutUint16Tail [encoding.binary.bigEndian.TypeAssumptions]
    (be : encoding.binary.bigEndian) (l : Loc) (n lo : Nat) (B : List w8)
    (v : w16) (hB : B.length = n) (hhi : lo + 2 ≤ n) (hn : n < 2 ^ 63) :
    {{ (l ↦ (array.mk (n : Int) B : GoArray w8 n) : IProp GF) }}
      (App (App (Val #(methods encoding.binary.bigEndian.ty go!"PutUint16" #be))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 (lo : Int))) l)
          (W64 (n : Int) - W64 (lo : Int)) (W64 (n : Int) - W64 (lo : Int))))) (Val #v))
    {{ RET #(); l ↦ (array.mk (n : Int)
        (B.take lo ++ ofU8 (BtcLean.Shrincs.toBytesBE 2 v.toNat) ++ B.drop (lo + 2)) :
          GoArray w8 n) }} := by
  iintro %Φ Hl HΦ
  have wl := array_window (V := w8) (GF := GF) l n lo n B (DFrac.own 1) (by omega) le_rfl hn
  have hlo' : sint.Z (W64 (lo : Int)) = (lo : Int) := by
    have : (lo : Int) < 2 ^ 63 := by omega
    word
  rw [hlo']
  icases wl $$ Hl with ⟨Hls, Hlw⟩
  have hsplit : (B.drop lo).take (n - lo) = (B.drop lo).take 2 ++ B.drop (lo + 2) := by
    rw [List.take_of_length_le (by simp; omega)]
    conv_lhs => rw [← List.take_append_drop 2 (B.drop lo)]
    rw [List.drop_drop, Nat.add_comm]
  rw [hsplit]
  wp_apply wpPutUint16 be _ ((B.drop lo).take 2) (B.drop (lo + 2)) v (by simp; omega)
    $$ [Hls] as Hls
  · iframe
  have hl2 : (ofU8 (BtcLean.Shrincs.toBytesBE 2 v.toNat)).length = 2 :=
    ofU8_toBytesBE_length 2 v.toNat
  ihave Hl := Hlw $$ %_ %(by simp only [List.length_append, hl2, List.length_drop]; omega) Hls
  have h4 : List.take lo B ++ (ofU8 (BtcLean.Shrincs.toBytesBE 2 v.toNat) ++
      List.drop (lo + 2) B) ++ List.drop n B =
      List.take lo B ++ ofU8 (BtcLean.Shrincs.toBytesBE 2 v.toNat) ++ List.drop (lo + 2) B := by
    rw [show List.drop n B = [] from List.drop_of_length_le (by omega)]; simp
  rw [h4]
  iapply HΦ
  iframe

/-- **`hGrind` is the spec's `H_grind`.** With `t.h` a SHA-256 digest,
`t.midstate` the marshaled state of a digest that has absorbed
`pkSeed ++ 0^48`, and `UnmarshalContract`, `t.hGrind(adrs, digest, counter)`
for an address array holding `adr.toBytes` and a 32-byte array holding `dg`
returns `hGrind pkSeed adr dg counter`. The hasher's `h` and `midstate`, the
address and the digest are kept. -/
theorem wpHGrind (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs ms : List w8) (dq : DFrac)
    (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (digest : Loc) (dg : List UInt8) (dd : DFrac) (counter : w16)
    (hii : v.h' = interface.ok ii)
    (hms : marshaled (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) ms) (hdg : dg.length = 32) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs ∗ v.midstate' ↦*{dq} ms ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"hGrind")) (Val #adrs))
        (Val #digest)) (Val #counter))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.hGrind pkSeed adr dg counter.toNat)) :
          GoArray w8 16);
        (∃ v' : hasher, t ↦ v' ∗ ⌜v'.h' = v.h' ∧ v'.midstate' = v.midstate'⌝) ∗
        (∃ bs', sha256Digest ii bs') ∗ v.midstate' ↦*{dq} ms ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) }} := by
  have := K.hasher_type; have := K.node_type; have := K.address_type; have := K.bigEndian_type
  iintro %Φ ⟨#Hpkg, Ht, Hdig, Hms, Ha, Hd⟩ HΦ
  wp_method_call
  wp_call
  ihave #Hle := bigEndian_global (zero_val _) K.bigEndian_nonnull
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  wp_auto
  obtain ⟨vh, vm, ⟨bufl⟩, vs⟩ := v
  ihave %Hbl := array_len _ _ _ _ $$ buf
  have hbl : bufl.length = 582 := by omega
  have hA : (ofU8 adr.toBytes).length = 22 := by
    simp [BtcLean.Shrincs.Address.toBytes_length]
  have hD : (ofU8 dg).length = 32 := by simp [hdg]
  have c1 := wpCopyPrefixInto (GF := GF) (t.[hasher, go!"buf"]) 582 0 bufl adrs 22 10
    (ofU8 adr.toBytes) da hbl hA (by omega) (by omega) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at c1
  wp_apply c1 $$ [buf Ha] as %r1' ⟨buf, Ha⟩
  · iframe
  set B1 := List.take 0 bufl ++ List.take 10 (ofU8 adr.toBytes) ++ List.drop (0 + 10) bufl
    with hB1
  have hB1l : B1.length = 582 := by simp [hB1, hA]; omega
  have c2 := wpCopyArrayInto (GF := GF) (t.[hasher, go!"buf"]) 582 10 B1 digest 32
    (ofU8 dg) dd hB1l hD (by omega) (by norm_num)
  simp only [Nat.cast_ofNat] at c2
  wp_apply c2 $$ [buf Hd] as %r2' ⟨buf, Hd⟩
  · iframe
  set B2 := List.take 10 B1 ++ ofU8 dg ++ List.drop (10 + 32) B1 with hB2
  have hB2l : B2.length = 582 := by simp [hB2, hB1l, hD]
  have c3 := wpClearWindow (GF := GF) (t.[hasher, go!"buf"]) 582 42 50 B2 hB2l (by omega)
    (by omega) (by norm_num)
  simp only [Nat.cast_ofNat] at c3
  wp_apply c3 $$ [buf] as buf
  · iframe
  set B3 := List.take 42 B2 ++ List.replicate (50 - 42) (W8 0) ++ List.drop 50 B2 with hB3
  have hB3l : B3.length = 582 := by simp [hB3, hB2l]
  wp_method_call
  wp_auto
  have c4 := wpPutUint16Tail (GF := GF) (zero_val _) (t.[hasher, go!"buf"]) 582 50 B3 counter
    hB3l (by omega) (by norm_num)
  simp only [Nat.cast_ofNat] at c4
  wp_apply c4 $$ [buf] as buf
  · iframe
  set B4 := List.take 50 B3 ++ ofU8 (BtcLean.Shrincs.toBytesBE 2 counter.toNat) ++
    List.drop (50 + 2) B3 with hB4
  have hB4l : B4.length = 582 := by
    simp [hB4, hB3l]
  wp_apply wpFinish K KS E hR marshaled HU t ⟨vh, vm, array.mk 582 B4, vs⟩ ii bs _ ms dq
      (W64 52) hii hms ⟨by decide, by decide⟩ $$ [Hdig Hms h midstate buf sum]
    as ⟨⟨%s, Ht⟩, Hdig, Hms⟩
  · iframe
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  have hbe : (ofU8 (BtcLean.Shrincs.toBytesBE 2 counter.toNat)).length = 2 :=
    ofU8_toBytesBE_length 2 counter.toNat
  have h52 : List.take 52 B4 = ofU8 (adr.toBytes.take 10 ++ dg ++ BtcLean.Shrincs.zeros 8 ++
      BtcLean.Shrincs.toBytesBE 2 counter.toNat) := by
    rw [hB4, hB3, hB2, hB1]
    simp [List.take_append, hA, hD, hbe, List.take_of_length_le, ofU8,
      BtcLean.Shrincs.zeros, BtcLean.Shrincs.replicate, List.drop_append]
  have hsp : (ofU8 (BtcLean.Sha256.sha256 (toU8 (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++
      List.take 52 B4)))).take 16 = ofU8 (BtcLean.Shrincs.hGrind pkSeed adr dg counter.toNat) := by
    rw [h52]
    simp only [TxscriptCrypto.toU8_append, TxscriptCrypto.toU8_ofU8, ofU8, List.map_take,
      BtcLean.Shrincs.hGrind, List.append_assoc]
  rw [hsp]
  iapply HΦ
  iframe
  ipureintro; exact ⟨rfl, rfl⟩

/-- `hGrind(adrs, digest, counter)` on a hasher keyed to `pkSeed` returns
`hGrind pkSeed adr dg counter` and gives the hasher, the address and the digest
back. -/
theorem wpHGrindRep (marshaled : List w8 → List w8 → Prop)
    (H : HasherHyps (GF := GF) marshaled)
    (t : Loc) (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (digest : Loc) (dg : List UInt8) (dd : DFrac) (counter : w16) (hdg : dg.length = 32) :
    {{ (sha256Pkg ∗ hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"hGrind")) (Val #adrs))
        (Val #digest)) (Val #counter))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.hGrind pkSeed adr dg counter.toNat)) :
          GoArray w8 16);
        hasherRep marshaled t pkSeed ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        digest ↦{dd} (array.mk 32 (ofU8 dg) : GoArray w8 32) }} := by
  iintro %Φ ⟨#Hpkg, Hr, Ha, Hd⟩ HΦ
  icases Hr with ⟨%v, %ii, %bs, %ms, %dq, Ht, %hii, Hdig, Hms, %hms⟩
  wp_apply wpHGrind H.code H.sha H.generic H.record marshaled H.unmarshal t v ii bs ms dq pkSeed
      adrs adr da digest dg dd counter hii hms hdg
      $$ [Ht Hdig Hms Ha Hd] as ⟨⟨%v', Ht, %hv'⟩, ⟨%bs', Hdig⟩, Hms, Ha, Hd⟩
  · iframe
  iapply HΦ
  iframe
  rw [← hv'.2]
  iexists v', ii, _, ms, dq
  iframe
  ipureintro; exact ⟨hv'.1.trans hii, hms⟩

end
end ShrincsGo
end Perennial
