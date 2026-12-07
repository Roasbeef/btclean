import Shrincs.WotsIndexes
import Txscript.Sighash.Writer

/-!
  # The SHRINCS hasher: `finish`, `tweak`, `f`, `h2` and `prf`

  Every tweakable hash and PRF of the Go package goes through
  `(*hasher).finish`: it restores the SHA-256 state saved after the padded
  `pk_seed` block (`UnmarshalBinary` on the `midstate` bytes), absorbs
  `buf[:size]`, sums into the 32-byte `sum` field and returns its first 16
  bytes. The SHA-256 `Write` and `Sum` steps are the Script proofs' proved
  `digestWriteSpec` and `wpDigestSum`, so `finish` computes BtcLean's
  `Sha256.sha256`.

  What is assumed instead of proved: `UnmarshalContract`, a contract on
  `(*sha256.Digest).UnmarshalBinary` (hasher option (b) of the brief): for an
  abstract relation `marshaled pre ms`, unmarshaling bytes `ms` returns `nil`
  and leaves a digest that has absorbed `pre`. The matching contract on
  `MarshalBinary`, which `newHasher` needs to establish `marshaled`, is not
  stated yet. Neither is proved from Go's `crypto/internal/fips140/sha256`
  source, whose marshaling code the Script snapshot translates but no proof
  covers.

  Checked claims:
  - `wpSumIntoArray`: `h.Sum(a[:0])` on a 32-byte array writes the digest
    into `a`, through `append`'s in-capacity path.
  - `wpFinish`: `finish(size)` returns the first 16 bytes of
    `SHA-256(pre ++ buf[:size])`, assuming `UnmarshalContract`.
  - `wpTweak`: `tweak(adrs, m)` returns the first 16 bytes of
    `SHA-256(pre ++ adrs ++ m)` for a message of at most 560 bytes.
  - `wpF`, `wpH2`, `wpPrf`: with `pre = pk_seed ++ 0^48`, `f`, `h2` and
    `prf` return the spec's `hashF`, `hashH` and `prf` of the address and
    nodes they are given.
  - `wpCopyArrayInto`: copying a whole byte array into a window of another
    overwrites exactly that window.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

/-- The Go form of a tweaked hash is the spec's: the first 16 bytes of
SHA-256 over the Go bytes of `pre`, `adrs` and `m` are the Go bytes of the first
16 bytes of SHA-256 over the spec's bytes. -/
theorem tweak_bytes (pre adrs m : List UInt8) :
    (ofU8 (BtcLean.Sha256.sha256 (toU8 (ofU8 pre ++ ofU8 adrs ++ ofU8 m)))).take 16 =
      ofU8 ((BtcLean.Sha256.sha256 (pre ++ adrs ++ m)).take 16) := by
  simp only [TxscriptCrypto.toU8_append, TxscriptCrypto.toU8_ofU8, ofU8, List.map_take]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`(*sha256.Digest).UnmarshalBinary` restores a marshaled state.** For a
relation `marshaled pre ms` saying that `ms` is the marshaled state of a digest
that has absorbed `pre`: unmarshaling `ms` into a SHA-256 (not SHA-224) digest
returns `nil` and leaves a digest that has absorbed `pre`. Go checks the
state's magic against the receiver's `is224`, so the restriction to SHA-256
receivers is needed: a SHA-224 receiver rejects a SHA-256 state. -/
def UnmarshalContract (marshaled : List w8 → List w8 → Prop) : Prop :=
  ∀ (p : Loc) (v : Digest) (pre ms : List w8) (sl : GoSlice) (dq : DFrac),
    v.is224' = false → marshaled pre ms →
    {{ (p ↦ v ∗ sl ↦*{dq} ms : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Digest.ty @!! go!"UnmarshalBinary")) (Val #sl))
    {{ RET #interface.nil; ∃ v' : Digest, p ↦ v' ∗ ⌜absorbed v' pre⌝ ∗ sl ↦*{dq} ms }}

/-- `h.Sum(a[:0])` for a SHA-256 digest `h` that has absorbed `bs` and a 32-byte
array `a` writes `SHA-256(bs)` into `a`, since the digest fits the slice's
capacity, and leaves the digest unchanged. -/
theorem wpSumIntoArray (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (ii : GoInterfaceOk) (bs : List w8) (a : Loc) (arr : GoArray w8 32) :
    {{ (sha256Pkg ∗ sha256Digest ii bs ∗ a ↦ arr : IProp GF) }}
      (App (Val #(methods ii.ty go!"Sum" ii.v))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) a) (W64 0 - W64 0) (W64 32 - W64 0))))
    {{ (s : GoSlice), RET #s; sha256Digest ii bs ∗
        a ↦ (array.mk 32 (ofU8 (BtcLean.Sha256.sha256 (toU8 bs))) : GoArray w8 32) }} := by
  iintro %Φ ⟨#Hpkg, Hdig, Ha⟩ HΦ
  iapply wpDigestSum KS E hR ii bs _ Φ
  iframe Hdig Hpkg
  iintro Hdig %hs Hhs
  ihave %Hhl := ownSlice_len $$ Hhs
  have h32 : (ofU8 (BtcLean.Sha256.sha256 (toU8 bs))).length = 32 := by
    simp [BtcLean.Sha256.sha256_length]
  have hhs : hs.len = W64 32 := by
    have h1 : sint.nat hs.len = 32 := by rw [← Hhl.1, h32]
    have h2 := Hhl.2
    simp only [sint.nat] at h1
    word
  obtain ⟨al⟩ := arr
  ihave %Hal := array_len _ _ _ _ $$ Ha
  have wa := array_window (V := w8) (GF := GF) a 32 0 32 al (DFrac.own 1) (by omega) (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wa
  icases wa $$ Ha with ⟨Hwin, Hww⟩
  iapply wp_slice_append_fits (st := go.byte.SliceType) (t := go.byte) (V := w8)
    (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) a) (W64 0 - W64 0) (W64 32 - W64 0)) hs _
    ⟨(by decide : (0 : Int) ≤ sint.Z (W64 0 - W64 0)), by rw [hhs]; decide⟩
    (by
      change sint.Z (W64 0 - W64 0) + sint.Z hs.len ≤ sint.Z (W64 32 - W64 0)
      rw [hhs]; decide)
  have e0 : (W64 0 - W64 0 : w64) = W64 0 := rfl
  have z0 : sint.Z (W64 0) = 0 := rfl
  have hsl : slice.slice (slice.mk (arrayIndexRef w8 0 a) (W64 0) (W64 32 - W64 0)) w8 (W64 0)
      (W64 0 + W64 32) = slice.mk (arrayIndexRef w8 0 a) (W64 32 - W64 0) (W64 32 - W64 0) := by
    simp only [slice.slice, sliceIndexRef, z0, go.arrayIndexRef_0]
    rfl
  simp only [e0, z0, hhs, hsl]
  wp_apply wp_slice_copy (V := w8) _ _ hs _ _ $$ [Hwin Hhs] as %n ⟨%Hn, Hwin, Hhs⟩
  · iframe
  isplitr
  · ipureintro; exact isPanic_intoVal _
  imodintro
  iexists slice.mk (arrayIndexRef w8 0 a) (W64 32 - W64 0) (W64 32 - W64 0)
  isplitr
  · ipureintro; rfl
  have hd : List.take (List.take 32 al).length (ofU8 (BtcLean.Sha256.sha256 (toU8 bs))) ++
      List.drop (ofU8 (BtcLean.Sha256.sha256 (toU8 bs))).length (List.take 32 al) =
      ofU8 (BtcLean.Sha256.sha256 (toU8 bs)) := by
    rw [List.take_of_length_le (by simp [BtcLean.Sha256.sha256_length]; omega),
      List.drop_of_length_le (by simp [BtcLean.Sha256.sha256_length]),
      List.append_nil]
  have hd2 : List.drop 32 al = [] := List.drop_of_length_le (by omega)
  simp only [hd, hd2, List.take_zero, List.nil_append, List.append_nil]
  ihave Ha := Hww $$ %_ %h32 Hwin
  iapply HΦ
  iframe

/-- Copying a whole `k`-byte array `s` into the window `l[lo:]` of an
`n`-byte array, with `lo + k ≤ n`, overwrites bytes `lo` to `lo + k` of `l` with
`s`'s bytes and gives `s` back. -/
theorem wpCopyArrayInto (l : Loc) (n lo : Nat) (B : List w8) (s : Loc) (k : Nat) (S : List w8)
    (ds : DFrac) (hB : B.length = n) (hS : S.length = k) (hfit : lo + k ≤ n) (hn : n < 2 ^ 63) :
    {{ (l ↦ (array.mk (n : Int) B : GoArray w8 n) ∗
        s ↦{ds} (array.mk (k : Int) S : GoArray w8 k) : IProp GF) }}
      (App (App (Val #(functions go.copy [go.byte.SliceType]))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 (lo : Int))) l)
          (W64 (n : Int) - W64 (lo : Int)) (W64 (n : Int) - W64 (lo : Int)))))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) s)
          (W64 (k : Int) - W64 0) (W64 (k : Int) - W64 0))))
    {{ (r : w64), RET #r; l ↦ (array.mk (n : Int) (B.take lo ++ S ++ B.drop (lo + k)) :
          GoArray w8 n) ∗ s ↦{ds} (array.mk (k : Int) S : GoArray w8 k) }} := by
  iintro %Φ ⟨Hl, Hs⟩ HΦ
  have wl := array_window (V := w8) (GF := GF) l n lo n B (DFrac.own 1) (by omega) le_rfl hn
  have ws := array_window (V := w8) (GF := GF) s k 0 k S ds (by omega) le_rfl (by omega)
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
  have h2 : (S.drop 0).take (k - 0) = S := by simp [List.take_of_length_le, hS]
  rw [h2] at Hr ⊢
  have h3 : List.take ((B.drop lo).take (n - lo)).length S ++
      List.drop S.length ((B.drop lo).take (n - lo)) = S ++ B.drop (lo + k) := by
    rw [h1, List.take_of_length_le (by omega), hS, List.drop_take, List.drop_drop,
      List.take_of_length_le (by simp; omega)]
  rw [h3]
  ihave Hl := Hlw $$ %_ %(by simp [hS]; omega) Hls
  ihave Hs := Hsw $$ %_ %(by simp [hS]) Hss
  rw [show List.take 0 S ++ S ++ List.drop k S = S by
    rw [List.drop_of_length_le (by omega)]; simp]
  have h4 : List.take lo B ++ (S ++ List.drop (lo + k) B) ++ List.drop n B =
      List.take lo B ++ S ++ List.drop (lo + k) B := by
    rw [show List.drop n B = [] from List.drop_of_length_le (by omega)]; simp
  rw [h4]
  iapply HΦ
  iframe

/-- **`finish` hashes the midstate's prefix and the buffer.** Given that `t.h`
is a SHA-256 digest (in any state), that `t.midstate` holds a marshaled state of
a digest that has absorbed `pre`, and that `UnmarshalContract` holds,
`t.finish(size)` for `0 ≤ size ≤ 582` returns the first 16 bytes of
`SHA-256(pre ++ t.buf[:size])`. Afterwards `t.sum` holds some 32 bytes, the
digest has absorbed `pre ++ t.buf[:size]`, and every other field of `t` is
unchanged. -/
theorem wpFinish (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs pre ms : List w8) (dq : DFrac)
    (size : w64) (hii : v.h' = interface.ok ii) (hms : marshaled pre ms)
    (hsize : 0 ≤ sint.Z size ∧ sint.Z size ≤ 582) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs ∗ v.midstate' ↦*{dq} ms : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"finish")) (Val #size))
    {{ RET #(array.mk 16 ((ofU8 (BtcLean.Sha256.sha256
          (toU8 (pre ++ v.buf'.arr.take (sint.Z size).toNat)))).take 16) : GoArray w8 16);
        (∃ s : GoArray w8 32, t ↦ { v with sum' := s }) ∗
        sha256Digest ii (pre ++ v.buf'.arr.take (sint.Z size).toNat) ∗
        v.midstate' ↦*{dq} ms }} := by
  have := K.hasher_type; have := KS.digest_type; have := KS.hash_type
  have := K.binaryUnmarshaler_type; have := K.node_type
  iintro %Φ ⟨#Hpkg, Ht, Hdig, Hms⟩ HΦ
  wp_method_call
  wp_call
  icases Hdig with ⟨%p, %d, %Hii, Hp, %Hd⟩
  subst Hii
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  wp_auto
  have hts : go.typeSetContains (go.GoType.PointerType Digest.ty)
      encoding.BinaryUnmarshaler.ty = true := by go_type_set
  rw [hii]
  simp only [hts, ↓reduceIte]
  wp_auto
  wp_apply HU p d pre ms v.midstate' dq Hd.2.2 hms $$ [Hp Hms] as ⟨%d1, Hp, %Hd1, Hms⟩
  · iframe
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z size ∧ sint.Z size ≤ 582 :=
    ⟨by decide, hsize.1, hsize.2⟩
  simp only [hb, _root_.and_self, ↓reduceIte]
  have wb := array_window (V := w8) (GF := GF) (t.[hasher, go!"buf"]) 582 0 (sint.Z size).toNat
    v.buf'.arr (DFrac.own 1) (by omega) (by omega) (by norm_num)
  have hsz : W64 (((sint.Z size).toNat : Nat) : Int) = size := by word
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, hsz] at wb
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  ihave %Hbl := array_len _ _ _ _ $$ buf
  icases wb $$ buf with ⟨Hbs, Hbw⟩
  wp_auto
  ihave #Hw := digestWriteSpec KS E (interface.mk (go.GoType.PointerType Digest.ty) #p) $$ Hpkg
  wp_apply (TxscriptSighash.writeSpec_write (interface.mk (go.GoType.PointerType Digest.ty) #p)
      (sha256Digest (GF := GF) (interface.mk (go.GoType.PointerType Digest.ty) #p)) pre _ _ _)
      $$ [Hp Hbs] as ⟨Hdig, Hbs⟩
  · iframe Hw Hbs
    iexists p, d1
    iframe
    ipureintro; exact ⟨rfl, Hd1⟩
  have hbl : (582 : Int) = v.buf'.arr.length := Hbl
  ihave Hbuf := Hbw $$ %_ %(by simp; omega) Hbs
  wp_apply wpSumIntoArray KS E hR (interface.mk (go.GoType.PointerType Digest.ty) #p) _ _ v.sum'
    $$ [Hdig sum] as %s ⟨Hdig, sum⟩
  · iframe
  wp_auto
  set D := ofU8 (BtcLean.Sha256.sha256 (toU8 (pre ++ List.take (sint.Z size).toNat v.buf'.arr)))
    with hD
  have hD32 : D.length = 32 := by simp [hD, BtcLean.Sha256.sha256_length]
  have wo := array_window (V := w8) (GF := GF) out_ptr 16 0 16 (zero_val (GoArray w8 16)).arr
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  have ws := array_window (V := w8) (GF := GF) (t.[hasher, go!"sum"]) 32 0 16 D
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wo ws
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wo $$ out with ⟨Hos, How⟩
  icases ws $$ sum with ⟨Hss, Hsw⟩
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hos Hss] as %n ⟨%Hn, Hos, Hss⟩
  · iframe
  have hz16 : (zero_val (GoArray w8 16)).arr = List.replicate 16 (W8 0) := rfl
  ihave Hout := How $$ %_ %(by simp [hD32, hz16]) Hos
  ihave Hsum := Hsw $$ %_ %(by simp [hD32]) Hss
  wp_auto
  have hout : List.take 0 (List.replicate 16 (zero_val w8)) ++
      (List.take (List.take 16 (List.replicate 16 (zero_val w8))).length (List.take 16 D) ++
        List.drop (List.take 16 D).length (List.take 16 (List.replicate 16 (zero_val w8)))) ++
      List.drop 16 (List.replicate 16 (zero_val w8)) = List.take 16 D := by
    simp [hD32]
  have hsum : List.take 0 D ++ List.take 16 D ++ List.drop 16 D = D := by simp
  have hbuf : List.take 0 v.buf'.arr ++ List.take (sint.Z size).toNat v.buf'.arr ++
      List.drop (sint.Z size).toNat v.buf'.arr = v.buf'.arr := by simp
  rw [hout, hsum, hbuf]
  iapply HΦ
  iframe
  iexists array.mk 32 D
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe
/-- **`tweak` hashes the address and the message after the midstate's
prefix.** With `t.h` a SHA-256 digest, `t.midstate` the marshaled state of a
digest that has absorbed `pre`, and `UnmarshalContract`, `t.tweak(adrs, m)`
for a 22-byte address array and a slice of at most 560 bytes returns the first
16 bytes of `SHA-256(pre ++ adrs ++ m)`. Afterwards `t.h` and `t.midstate` are
unchanged, the digest has absorbed `pre ++ adrs ++ m`, and the address and the
message are given back. -/
theorem wpTweak (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs pre ms : List w8) (dq : DFrac)
    (adrs : Loc) (a : List w8) (da : DFrac) (msl : GoSlice) (mb : List w8) (dm : DFrac)
    (hii : v.h' = interface.ok ii) (hms : marshaled pre ms) (ha : a.length = 22)
    (hmb : mb.length ≤ 560) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs ∗ v.midstate' ↦*{dq} ms ∗
        adrs ↦{da} (array.mk 22 a : GoArray w8 22) ∗ msl ↦*{dm} mb : IProp GF) }}
      (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"tweak")) (Val #adrs))
        (Val #msl))
    {{ RET #(array.mk 16 ((ofU8 (BtcLean.Sha256.sha256 (toU8 (pre ++ a ++ mb)))).take 16) :
          GoArray w8 16);
        (∃ v' : hasher, t ↦ v' ∗ ⌜v'.h' = v.h' ∧ v'.midstate' = v.midstate'⌝) ∗
        sha256Digest ii (pre ++ a ++ mb) ∗ v.midstate' ↦*{dq} ms ∗
        adrs ↦{da} (array.mk 22 a : GoArray w8 22) ∗ msl ↦*{dm} mb }} := by
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Ht, Hdig, Hms, Ha, Hm⟩ HΦ
  wp_method_call
  wp_call
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  wp_auto
  obtain ⟨vh, vm, ⟨bufl⟩, vs⟩ := v
  ihave %Hbl := array_len _ _ _ _ $$ buf
  have hbl : bufl.length = 582 := by omega
  ihave %Hml := ownSlice_len $$ Hm
  have wb := array_window (V := w8) (GF := GF) (t.[hasher, go!"buf"]) 582 0 582 bufl
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  have wa := array_window (V := w8) (GF := GF) adrs 22 0 22 a da (by omega) (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wb wa
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wb $$ buf with ⟨Hbs, Hbw⟩
  icases wa $$ Ha with ⟨Has, Haw⟩
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hbs Has] as %n ⟨%Hn, Hbs, Has⟩
  · iframe
  have hc1 : List.take (List.take 582 bufl).length (List.take 22 a) ++
      List.drop (List.take 22 a).length (List.take 582 bufl) = a ++ bufl.drop 22 := by
    rw [List.take_of_length_le (l := bufl) (by omega), List.take_of_length_le (l := a) (by omega),
      List.take_of_length_le (by omega), ha]
  simp only [hc1]
  ihave Hbuf := Hbw $$ %_ %(by simp; omega) Hbs
  ihave Ha := Haw $$ %_ %(by simp; omega) Has
  have hb1 : List.take 0 bufl ++ (a ++ List.drop 22 bufl) ++ List.drop 582 bufl =
      a ++ List.drop 22 bufl := by
    rw [show List.drop 582 bufl = [] from List.drop_of_length_le (by omega)]; simp
  have ha1 : List.take 0 a ++ List.take 22 a ++ List.drop 22 a = a := by simp
  simp only [hb1, ha1]
  have wb2 := array_window (V := w8) (GF := GF) (t.[hasher, go!"buf"]) 582 22 582
    (a ++ List.drop 22 bufl) (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat] at wb2
  rw [show sint.Z (W64 22) = ((22 : Nat) : Int) from rfl]
  icases wb2 $$ Hbuf with ⟨Hbs, Hbw⟩
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hbs Hm] as %n2 ⟨%Hn2, Hbs, Hm⟩
  · iframe
  have hd22 : List.drop 22 (a ++ List.drop 22 bufl) = List.drop 22 bufl := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  have ht560 : List.take (582 - 22) (List.drop 22 bufl) = List.drop 22 bufl :=
    List.take_of_length_le (by simp; omega)
  have hc2 : List.take (List.take (582 - 22) (List.drop 22 (a ++ List.drop 22 bufl))).length mb ++
      List.drop mb.length (List.take (582 - 22) (List.drop 22 (a ++ List.drop 22 bufl))) =
      mb ++ List.drop (22 + mb.length) bufl := by
    rw [hd22, ht560, List.take_of_length_le (by simp; omega), List.drop_drop]
  simp only [hc2]
  ihave Hbuf := Hbw $$ %_ %(by simp; omega) Hbs
  have hc3 : List.take 22 (a ++ List.drop 22 bufl) ++ (mb ++ List.drop (22 + mb.length) bufl) ++
      List.drop 582 (a ++ List.drop 22 bufl) = a ++ mb ++ List.drop (22 + mb.length) bufl := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_of_length_le (l := a ++ _) (by simp; omega)]
    simp
  simp only [hc3]
  wp_auto
  have hsz : sint.Z (W64 22 + msl.len) = 22 + (mb.length : Int) := by
    have h1 := Hml.1
    have h2 := Hml.2
    simp only [sint.nat] at h1
    word
  have hB : (a ++ mb ++ List.drop (22 + mb.length) bufl).length = 582 := by simp; omega
  wp_apply wpFinish K KS E hR marshaled HU t
      ⟨vh, vm, array.mk 582 (a ++ mb ++ List.drop (22 + mb.length) bufl), vs⟩ ii bs pre ms dq _
      hii hms ⟨by omega, by omega⟩ $$ [Hdig Hms h midstate Hbuf sum]
    as ⟨⟨%s, Ht⟩, Hdig, Hms⟩
  · iframe
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  have hpre : List.take (sint.Z (W64 22 + msl.len)).toNat
      (a ++ mb ++ List.drop (22 + mb.length) bufl) = a ++ mb := by
    rw [hsz, show (22 + (mb.length : Int)).toNat = (a ++ mb).length by simp; omega,
      List.take_left]
  rw [hpre, List.append_assoc]
  iapply HΦ
  iframe
  ipureintro; exact ⟨rfl, rfl⟩

/-- **`f` is the spec's `F`.** With `t.h` a SHA-256 digest, `t.midstate` the
marshaled state of a digest that has absorbed `pkSeed ++ 0^48`, and
`UnmarshalContract`, `t.f(adrs, m)` for an address array holding
`adr.toBytes` and a node holding the 16 bytes `m1` returns
`hashF pkSeed adr m1`. The hasher's `h` and `midstate`, the address and the
node are kept. -/
theorem wpF (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs ms : List w8) (dq : DFrac)
    (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (m : Loc) (m1 : List UInt8) (dm : DFrac)
    (hii : v.h' = interface.ok ii)
    (hms : marshaled (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) ms) (hm1 : m1.length = 16) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs ∗ v.midstate' ↦*{dq} ms ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) : IProp GF) }}
      (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"f")) (Val #adrs)) (Val #m))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.hashF pkSeed adr m1)) : GoArray w8 16);
        (∃ v' : hasher, t ↦ v' ∗ ⌜v'.h' = v.h' ∧ v'.midstate' = v.midstate'⌝) ∗
        sha256Digest ii (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ m1)) ∗
        v.midstate' ↦*{dq} ms ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) }} := by
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Ht, Hdig, Hms, Ha, Hm⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  have wm := array_window (V := w8) (GF := GF) m 16 0 16 (ofU8 m1) dm (by omega) (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wm
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wm $$ Hm with ⟨Hms1, Hmw⟩
  have hl : (ofU8 m1).length = 16 := by simp [hm1]
  rw [show List.take 16 (ofU8 m1) = ofU8 m1 from List.take_of_length_le (by omega)]
  wp_apply wpTweak K KS E hR marshaled HU t v ii bs _ ms dq adrs (ofU8 adr.toBytes) da _
      (ofU8 m1) dm hii hms (by simp [BtcLean.Shrincs.Address.toBytes_length]) (by omega)
      $$ [Hdig Hms Ht Ha Hms1] as ⟨Ht, Hdig, Hms, Ha, Hms1⟩
  · iframe
  ihave Hm := Hmw $$ %_ %hl Hms1
  have hm' : List.take 0 (ofU8 m1) ++ ofU8 m1 ++ List.drop 16 (ofU8 m1) = ofU8 m1 := by
    rw [List.drop_of_length_le (by omega)]; simp
  have hdig : ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ ofU8 adr.toBytes ++ ofU8 m1 =
      ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ m1) := by
    simp only [ofU8, List.map_append]
  rw [tweak_bytes, hm', hdig, show (BtcLean.Sha256.sha256
    (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ m1)).take 16 =
      BtcLean.Shrincs.hashF pkSeed adr m1 from rfl]
  iapply HΦ
  iframe

/-- **`prf` is the spec's `PRF`.** With `t.h` a SHA-256 digest, `t.midstate` the
marshaled state of a digest that has absorbed `pkSeed ++ 0^48`, and
`UnmarshalContract`, `t.prf(adrs, m)` for an address array holding
`adr.toBytes` and a node holding the 16-byte secret seed `m1` returns
`prf pkSeed m1 adr`. The hasher's `h` and `midstate`, the address and the
node are kept. -/
theorem wpPrf (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs ms : List w8) (dq : DFrac)
    (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (m : Loc) (m1 : List UInt8) (dm : DFrac)
    (hii : v.h' = interface.ok ii)
    (hms : marshaled (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) ms) (hm1 : m1.length = 16) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs ∗ v.midstate' ↦*{dq} ms ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) : IProp GF) }}
      (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"prf")) (Val #adrs)) (Val #m))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.prf pkSeed m1 adr)) : GoArray w8 16);
        (∃ v' : hasher, t ↦ v' ∗ ⌜v'.h' = v.h' ∧ v'.midstate' = v.midstate'⌝) ∗
        sha256Digest ii (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ m1)) ∗
        v.midstate' ↦*{dq} ms ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) }} := by
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Ht, Hdig, Hms, Ha, Hm⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  have wm := array_window (V := w8) (GF := GF) m 16 0 16 (ofU8 m1) dm (by omega) (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wm
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wm $$ Hm with ⟨Hms1, Hmw⟩
  have hl : (ofU8 m1).length = 16 := by simp [hm1]
  rw [show List.take 16 (ofU8 m1) = ofU8 m1 from List.take_of_length_le (by omega)]
  wp_apply wpTweak K KS E hR marshaled HU t v ii bs _ ms dq adrs (ofU8 adr.toBytes) da _
      (ofU8 m1) dm hii hms (by simp [BtcLean.Shrincs.Address.toBytes_length]) (by omega)
      $$ [Hdig Hms Ht Ha Hms1] as ⟨Ht, Hdig, Hms, Ha, Hms1⟩
  · iframe
  ihave Hm := Hmw $$ %_ %hl Hms1
  have hm' : List.take 0 (ofU8 m1) ++ ofU8 m1 ++ List.drop 16 (ofU8 m1) = ofU8 m1 := by
    rw [List.drop_of_length_le (by omega)]; simp
  have hdig : ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ ofU8 adr.toBytes ++ ofU8 m1 =
      ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ m1) := by
    simp only [ofU8, List.map_append]
  rw [tweak_bytes, hm', hdig, show (BtcLean.Sha256.sha256
    (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ m1)).take 16 =
      BtcLean.Shrincs.prf pkSeed m1 adr from rfl]
  iapply HΦ
  iframe

/-- **`h2` is the spec's `H`.** With `t.h` a SHA-256 digest, `t.midstate` the
marshaled state of a digest that has absorbed `pkSeed ++ 0^48`, and
`UnmarshalContract`, `t.h2(adrs, left, right)` for an address array holding
`adr.toBytes` and nodes holding the 16 bytes `l1` and `r1` returns
`hashH pkSeed adr (l1 ++ r1)`. The hasher's `h` and `midstate`, the address
and the nodes are kept. -/
theorem wpH2 (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs ms : List w8) (dq : DFrac)
    (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (left right : Loc) (l1 r1 : List UInt8) (dl dr : DFrac)
    (hii : v.h' = interface.ok ii)
    (hms : marshaled (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) ms)
    (hl1 : l1.length = 16) (hr1 : r1.length = 16) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs ∗ v.midstate' ↦*{dq} ms ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        left ↦{dl} (array.mk 16 (ofU8 l1) : GoArray w8 16) ∗
        right ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"h2")) (Val #adrs))
        (Val #left)) (Val #right))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.hashH pkSeed adr (l1 ++ r1))) : GoArray w8 16);
        (∃ v' : hasher, t ↦ v' ∗ ⌜v'.h' = v.h' ∧ v'.midstate' = v.midstate'⌝) ∗
        sha256Digest ii (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ (l1 ++ r1))) ∗
        v.midstate' ↦*{dq} ms ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        left ↦{dl} (array.mk 16 (ofU8 l1) : GoArray w8 16) ∗
        right ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) }} := by
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Ht, Hdig, Hms, Ha, Hl, Hr⟩ HΦ
  wp_method_call
  wp_call
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  wp_auto
  obtain ⟨vh, vm, ⟨bufl⟩, vs⟩ := v
  ihave %Hbl := array_len _ _ _ _ $$ buf
  have hbl : bufl.length = 582 := by omega
  have hA : (ofU8 adr.toBytes).length = 22 := by
    simp [BtcLean.Shrincs.Address.toBytes_length]
  have hL : (ofU8 l1).length = 16 := by simp [hl1]
  have hR' : (ofU8 r1).length = 16 := by simp [hr1]
  have c1 := wpCopyArrayInto (GF := GF) (t.[hasher, go!"buf"]) 582 0 bufl adrs 22
    (ofU8 adr.toBytes) da hbl hA (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at c1
  wp_apply c1 $$ [buf Ha] as %r1' ⟨buf, Ha⟩
  · iframe
  set B1 := List.take 0 bufl ++ ofU8 adr.toBytes ++ List.drop (0 + 22) bufl with hB1
  have hB1l : B1.length = 582 := by simp [hB1, hA]; omega
  have c2 := wpCopyArrayInto (GF := GF) (t.[hasher, go!"buf"]) 582 22 B1 left 16
    (ofU8 l1) dl hB1l hL (by omega) (by norm_num)
  simp only [Nat.cast_ofNat] at c2
  wp_apply c2 $$ [buf Hl] as %r2' ⟨buf, Hl⟩
  · iframe
  set B2 := List.take 22 B1 ++ ofU8 l1 ++ List.drop (22 + 16) B1 with hB2
  have hB2l : B2.length = 582 := by simp [hB2, hB1l, hL]
  have c3 := wpCopyArrayInto (GF := GF) (t.[hasher, go!"buf"]) 582 38 B2 right 16
    (ofU8 r1) dr hB2l hR' (by omega) (by norm_num)
  simp only [Nat.cast_ofNat] at c3
  wp_apply c3 $$ [buf Hr] as %r3' ⟨buf, Hr⟩
  · iframe
  set B3 := List.take 38 B2 ++ ofU8 r1 ++ List.drop (38 + 16) B2 with hB3
  have hB3l : B3.length = 582 := by simp [hB3, hB2l, hR']
  wp_apply wpFinish K KS E hR marshaled HU t ⟨vh, vm, array.mk 582 B3, vs⟩ ii bs _ ms dq
      (W64 54) hii hms ⟨by decide, by decide⟩ $$ [Hdig Hms h midstate buf sum]
    as ⟨⟨%s, Ht⟩, Hdig, Hms⟩
  · iframe
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  have h54 : List.take 54 B3 = ofU8 adr.toBytes ++ ofU8 (l1 ++ r1) := by
    rw [hB3, hB2, hB1]
    simp only [List.take_append, List.take_take, hA, hL, hR', List.length_append,
      List.length_take, List.take_zero, List.nil_append, List.take_of_length_le (le_of_eq hA)]
    simp [ofU8, List.take_of_length_le, hl1, hr1, BtcLean.Shrincs.Address.toBytes_length]
  have h54' : ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ List.take 54 B3 =
      ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ ofU8 adr.toBytes ++ ofU8 (l1 ++ r1) := by
    rw [h54, List.append_assoc]
  have hdig : ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ (ofU8 adr.toBytes ++ ofU8 (l1 ++ r1)) =
      ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ (l1 ++ r1)) := by
    simp only [ofU8, List.map_append, List.append_assoc]
  rw [h54', tweak_bytes, ← hdig, List.append_assoc, show (BtcLean.Sha256.sha256
    (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ (l1 ++ r1))).take 16 =
      BtcLean.Shrincs.hashH pkSeed adr (l1 ++ r1) from rfl]
  iapply HΦ
  iframe
  ipureintro; exact ⟨rfl, rfl⟩

end
end ShrincsGo
end Perennial
