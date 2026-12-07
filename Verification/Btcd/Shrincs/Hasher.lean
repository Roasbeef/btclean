import Shrincs.WotsIndexes
import Txscript.Sighash.Writer

/-!
  # The SHRINCS hasher's `finish`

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

/-- **`(*sha256.Digest).UnmarshalBinary` restores a marshaled state.** For a
relation `marshaled pre ms` saying that `ms` is the marshaled state of a digest
that has absorbed `pre`: unmarshaling `ms` into any SHA-256 digest returns `nil`
and leaves a digest that has absorbed `pre`. -/
def UnmarshalContract (marshaled : List w8 → List w8 → Prop) : Prop :=
  ∀ (p : Loc) (v : Digest) (pre ms : List w8) (sl : GoSlice) (dq : DFrac),
    marshaled pre ms →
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
  wp_apply HU p d pre ms v.midstate' dq hms $$ [Hp Hms] as ⟨%d1, Hp, %Hd1, Hms⟩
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
end
end ShrincsGo
end Perennial
