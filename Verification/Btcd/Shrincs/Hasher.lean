import Shrincs.WotsIndexes
import Shrincs.Sha256Marshal
import Txscript.Sighash.Writer

/-!
  # The SHRINCS hasher: `finish`, `tweak`, `f`, `h2` and `prf`

  Every tweakable hash and PRF of the Go package goes through
  `(*hasher).finish`: it restores the SHA-256 state saved after the padded
  `pk_seed` block (`UnmarshalBinary` on the `midstate` bytes), absorbs the
  padded `buf[:size]`, serializes the digest with `AppendBinary` into the
  `state` field and returns the first 16 bytes after the magic, which are
  the first four chaining words. The SHA-256 `Write` step is the Script
  proofs' proved `digestWriteSpec`, so `finish` computes BtcLean's
  `Sha256.sha256`.

  The restore step is the hypothesis `UnmarshalContract`, a contract on
  `(*sha256.Digest).UnmarshalBinary`: for a relation `marshaled pre ms`,
  unmarshaling bytes `ms` into a SHA-256 digest returns `nil` and leaves a
  digest that has absorbed `pre`. `Sha256Marshal.lean` proves it from Go's
  source for the concrete relation `marshaledSha256`
  (`unmarshalContract_of`).

  Checked claims:
  - `wpSumIntoWindow`: `h.Sum(a[lo:lo])` writes the digest into
    `a[lo:lo+32]`, through `append`'s in-capacity path.
  - `wpFinish`: `finish(size)` returns the first 16 bytes of
    `SHA-256(pre ++ buf[:size])`, assuming `UnmarshalContract`.
  - `wpTweak`: `tweak(adrs, m)` returns the first 16 bytes of
    `SHA-256(pre ++ adrs ++ m)` for a message of at most 560 bytes.
  - `wpF`, `wpH2`, `wpPrf`: with `pre = pk_seed ++ 0^48`, `f`, `h2` and
    `prf` return the spec's `hashF`, `hashH` and `prf` of the address and
    nodes they are given.
  - `wpFChain`: `fChain(adrs, x, from, to)` returns the spec's `chainSteps`
    of `hashF` over steps `from` to `to - 1`.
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

/-- The length `pad` rounds `size` message bytes up to. -/
def paddedLen (size : Nat) : Nat := (size + 9 + 63) / 64 * 64

/-- The bytes `pad` writes after `size` message bytes. -/
def padTail (size : Nat) : List w8 :=
  W8 128 :: List.replicate (paddedLen size - size - 9) (W8 0) ++
    ofU8 (BtcLean.Shrincs.toBytesBE 8 ((64 + size) * 8))

theorem bytes64_eq (n : Nat) (h : n < 2 ^ 64) :
    crypto.sha1.bytes64 (BitVec.ofNat 64 n) = ofU8 (BtcLean.Shrincs.toBytesBE 8 n) := by
  simp only [crypto.sha1.bytes64, BtcLean.Shrincs.toBytesBE, ofU8, List.map_cons,
    List.map_nil, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  simp only [Nat.div_div_eq_div_mul, List.cons.injEq, and_true]
  norm_num
  repeat (first | exact rfl | constructor)

theorem pad_eq (pre msg : List w8) (hpre : pre.length = 64) (hmsg : msg.length < 2 ^ 50) :
    crypto.sha1.pad (pre ++ msg) = pre ++ msg ++ padTail msg.length := by
  simp only [crypto.sha1.pad, padTail, List.length_append, hpre]
  rw [bytes64_eq _ (by omega)]
  have : (119 - (64 + msg.length) % 64) % 64 = paddedLen msg.length - msg.length - 9 := by
    simp only [paddedLen]; omega
  rw [this, show (BitVec.ofNat 8 0x80 : w8) = W8 128 from rfl,
    show (BitVec.ofNat 8 0 : w8) = W8 0 from rfl, Nat.add_comm 64 msg.length]
  simp

/-- The padding tail of a `size`-byte message is `paddedLen size - size`
bytes. -/
theorem padTail_length (size : Nat) : (padTail size).length = paddedLen size - size := by
  simp [padTail, paddedLen]; omega

/-- The Go-shaped SHA-256 of the Go bytes of `m` is the Go bytes of BtcLean's
SHA-256 of `m`. -/
theorem sha256_go (m : List UInt8) :
    TxscriptHash.S256.sha256 (ofU8 m) = ofU8 (BtcLean.Sha256.sha256 m) :=
  (TxscriptHash.Sha256Bridge.sha256_bv m).symm

/-- After a 64-byte prefix, compressing a message with its padding tail from
the initial state gives the digest bytes of SHA-256 of prefix and message. -/
theorem digest_padded (pre msg : List w8) (hpre : pre.length = 64)
    (hmsg : msg.length < 2 ^ 50) :
    TxscriptHash.S256.digestBytes (TxscriptHash.S256.compressAll TxscriptHash.S256.init
        (pre ++ msg ++ padTail msg.length)) =
      TxscriptHash.S256.sha256 (pre ++ msg) := by
  rw [TxscriptHash.S256.sha256, pad_eq pre msg hpre hmsg]

/-- The midstate's prefix, a 16-byte public seed padded with 48 zero bytes, is
one 64-byte block. -/
theorem seedBlock_length (pkSeed : List UInt8) (hpk : pkSeed.length = 16) :
    (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)).length = 64 := by
  simp [hpk, BtcLean.Shrincs.zeros, BtcLean.Shrincs.replicate]

/-- Running `k + 1` chain steps from `start` is running `k` steps and then
applying `step` at `start + k`. -/
theorem chainSteps_succ (step : Nat → List UInt8 → List UInt8) (x : List UInt8)
    (start k : Nat) :
    BtcLean.Shrincs.chainSteps step x start (k + 1) =
      step (start + k) (BtcLean.Shrincs.chainSteps step x start k) := by
  rw [BtcLean.Shrincs.chainSteps_add]
  rfl

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `h.Sum(a[lo:lo])` for a SHA-256 digest `h` that has absorbed `bs` and an
`n`-byte array `a` with `lo + 32 ≤ n` writes `SHA-256(bs)` into bytes `lo` to
`lo + 32` of `a`, since the digest fits the slice's capacity, and leaves the
digest unchanged. -/
theorem wpSumIntoWindow (KS : Sha256Code) (E : GenericSha256Executed)
    (hR : RecordApprovedSpec (GF := GF) (hG := hG))
    (ii : GoInterfaceOk) (bs : List w8) (a : Loc) (n lo : Nat) (al : List w8)
    (hfit : lo + 32 ≤ n) (hn : n < 2 ^ 63) :
    {{ (sha256Pkg ∗ sha256Digest ii bs ∗ a ↦ (array.mk (n : Int) al : GoArray w8 n) : IProp GF) }}
      (App (Val #(methods ii.ty go!"Sum" ii.v))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 (lo : Int))) a)
          (W64 (lo : Int) - W64 (lo : Int)) (W64 (n : Int) - W64 (lo : Int)))))
    {{ (s : GoSlice), RET #s; sha256Digest ii bs ∗
        a ↦ (array.mk (n : Int) (al.take lo ++ ofU8 (BtcLean.Sha256.sha256 (toU8 bs)) ++
          al.drop (lo + 32)) : GoArray w8 n) }} := by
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
  ihave %Hal := array_len _ _ _ _ $$ Ha
  have wa := array_window (V := w8) (GF := GF) a n lo (lo + 32) al (DFrac.own 1) (by omega)
    hfit hn
  icases wa $$ Ha with ⟨Hwin, Hww⟩
  have hlo : sint.Z (W64 (lo : Int)) = (lo : Int) := by
    have : (lo : Int) < 2 ^ 63 := by omega
    word
  have hn' : sint.Z (W64 (n : Int) - W64 (lo : Int)) = ((n - lo : Nat) : Int) := by
    have : (n : Int) < 2 ^ 63 := by omega
    have : ((n - lo : Nat) : Int) = (n : Int) - (lo : Int) := by omega
    rw [this]
    word
  iapply wp_slice_append_fits (st := go.byte.SliceType) (t := go.byte) (V := w8)
    (slice.mk (arrayIndexRef w8 (sint.Z (W64 (lo : Int))) a) (W64 (lo : Int) - W64 (lo : Int))
      (W64 (n : Int) - W64 (lo : Int))) hs _
    ⟨(by simp), by rw [hhs]; decide⟩
    (by
      change sint.Z (W64 (lo : Int) - W64 (lo : Int)) + sint.Z hs.len ≤
        sint.Z (W64 (n : Int) - W64 (lo : Int))
      rw [show (W64 (lo : Int) - W64 (lo : Int) : w64) = W64 0 by simp, hhs, hn',
        show sint.Z (W64 0) = 0 from rfl, show sint.Z (W64 32) = 32 from rfl]
      omega)
  have e0 : (W64 (lo : Int) - W64 (lo : Int) : w64) = W64 0 := by simp
  have hsl : slice.slice (slice.mk (arrayIndexRef w8 (lo : Int) a) (W64 0)
      (W64 (n : Int) - W64 (lo : Int))) w8 (W64 0) (W64 0 + W64 32) =
      slice.mk (arrayIndexRef w8 (lo : Int) a) (W64 ((lo + 32 : Nat) : Int) - W64 (lo : Int))
        (W64 (n : Int) - W64 (lo : Int)) := by
    simp only [slice.slice, sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
    congr 1
    · rw [show W64 ((lo + 32 : Nat) : Int) = W64 (lo : Int) + W64 32 by
        simp only [W64]; push_cast; exact BitVec.ofInt_add _ _]
      simp
    · simp
  simp only [e0, hlo, hhs, hsl]
  wp_apply wp_slice_copy (V := w8) _ _ hs _ _ $$ [Hwin Hhs] as %m ⟨%Hm, Hwin, Hhs⟩
  · iframe
  isplitr
  · ipureintro; exact isPanic_intoVal _
  imodintro
  iexists slice.mk (arrayIndexRef w8 (lo : Int) a)
    (W64 ((lo + 32 : Nat) : Int) - W64 (lo : Int)) (W64 (n : Int) - W64 (lo : Int))
  isplitr
  · ipureintro; rfl
  have hd : List.take (List.take (lo + 32 - lo) (List.drop lo al)).length
      (ofU8 (BtcLean.Sha256.sha256 (toU8 bs))) ++
      List.drop (ofU8 (BtcLean.Sha256.sha256 (toU8 bs))).length
        (List.take (lo + 32 - lo) (List.drop lo al)) =
      ofU8 (BtcLean.Sha256.sha256 (toU8 bs)) := by
    rw [List.take_of_length_le (by simp [BtcLean.Sha256.sha256_length]; omega),
      List.drop_of_length_le (by simp [BtcLean.Sha256.sha256_length]),
      List.append_nil]
  simp only [hd]
  ihave Ha := Hww $$ %_ %(by rw [h32]; omega) Hwin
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


/-- An owned byte array of positive length `n` gives the empty slice `a[:0]`
over it together with the slice's capacity, which covers the whole array. -/
theorem array_emptySlice (l : Loc) (n : Int) (hn : 0 < n ∧ n < 2 ^ 63) (a : GoArray w8 n) :
    (typedPointsto (GF := GF) l a (DFrac.own 1)) ⊢
      slice.mk (arrayIndexRef w8 0 l) (W64 0 - W64 0) (W64 n - W64 0) ↦* ([] : List w8) ∗
      ownSliceCap w8 (slice.mk (arrayIndexRef w8 0 l) (W64 0 - W64 0) (W64 n - W64 0))
        (DFrac.own 1) := by
  iintro H
  icases typedPointsto_not_null_dup _ _ _ $$ H with ⟨H, %Hnn⟩
  have hc : sint.Z (W64 n - W64 0) = n := by word
  rw [go.arrayIndexRef_0 _ _, ownSlice_unseal, ownSliceCap_unseal]
  unfold ownSliceDef ownSliceCapDef
  have e : sint.Z (W64 n - W64 0) - sint.Z (W64 0 - W64 0) = n := by
    rw [hc, show sint.Z (W64 0 - W64 0) = 0 from rfl, Int.sub_zero]
  simp only [sliceIndexRef]
  rw [e, show sint.Z (W64 0 - W64 0) = 0 from rfl, go.arrayIndexRef_0 _ _]
  isplitl []
  · iright
    isplit
    · iapply array_empty _ _ Hnn
    · ipureintro; omega
  · iright
    isplit
    · ipureintro; omega
    · iexists a
      iexact H

/-- The empty slice `a[:0]` over a byte array of positive length `n`, with its
capacity, gives back an owned array of length `n`. -/
theorem emptySlice_array (l : Loc) (n : Int) (hn : 0 < n ∧ n < 2 ^ 63) :
    (slice.mk (arrayIndexRef w8 0 l) (W64 0 - W64 0) (W64 n - W64 0) ↦* ([] : List w8) ∗
      ownSliceCap w8 (slice.mk (arrayIndexRef w8 0 l) (W64 0 - W64 0) (W64 n - W64 0))
        (DFrac.own 1) : IProp GF) ⊢
      ∃ a : GoArray w8 n, typedPointsto l a (DFrac.own 1) := by
  have hc : sint.Z (W64 n - W64 0) = n := by word
  rw [go.arrayIndexRef_0 _ _, ownSliceCap_unseal]
  unfold ownSliceCapDef
  have e : sint.Z (W64 n - W64 0) - sint.Z (W64 0 - W64 0) = n := by
    rw [hc, show sint.Z (W64 0 - W64 0) = 0 from rfl, Int.sub_zero]
  simp only [sliceIndexRef]
  rw [e, show sint.Z (W64 0 - W64 0) = 0 from rfl, go.arrayIndexRef_0 _ _]
  iintro ⟨-, ⟨%Hc | ⟨-, %a, Ha⟩⟩⟩
  · exfalso
    have h0 := congrArg sint.Z Hc.2.2
    simp only [show sint.Z (W64 0 - W64 0) = 0 from rfl, hc] at h0
    omega
  · iexists a
    iexact Ha

omit [GooseExts] [GooseSemantics] [GooseInterp] in
/-- Clearing the low six bits of a 64-bit word rounds it down to a multiple of
64. -/
theorem andNot63 (x : w64) : x &&& ~~~63#64 = (x / 64#64) * 64#64 := by bv_decide

/-- The digest fields of a hasher `v`: `w`, `restore` and `save` all hold the
digest `ii`, as `newHasher` sets them. -/
def DigestFields (v : hasher) (ii : GoInterfaceOk) : Prop :=
  v.w' = interface.ok ii ∧ v.restore' = interface.ok ii ∧ v.save' = interface.ok ii

/-- **`pad` writes the SHA-256 padding after the input.** `t.pad(size)` for
`size ≤ 582` writes `padTail size` into `t.buf` from byte `size` on and returns
`paddedLen size`, a whole number of blocks; no other byte or field changes. -/
theorem wpPad (K : ShrincsCode) (t : Loc) (v : hasher) (size : Nat) (hsize : size ≤ 582) :
    {{ (t ↦ v : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"pad")) (Val #(W64 (size : Int))))
    {{ RET #(W64 (paddedLen size : Int));
        t ↦ { v with buf' := array.mk 640 (v.buf'.arr.take size ++ padTail size ++
          v.buf'.arr.drop (paddedLen size)) } ∗ ⌜v.buf'.arr.length = 640⌝ }} := by
  have := K.hasher_type; have := K.bigEndian_type
  obtain ⟨vw, vr, vs, vm, ⟨bufl⟩, vst⟩ := v
  iintro %Φ Ht HΦ
  wp_method_call
  wp_call
  ihave #Hle := bigEndian_global (zero_val _) K.bigEndian_nonnull
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  wp_auto
  have hP : paddedLen size ≤ 640 ∧ size + 9 ≤ paddedLen size ∧ paddedLen size % 64 = 0 := by
    simp only [paddedLen]; omega
  have hmask : (W64 (size : Int) + W64 9 + W64 64 - W64 1 &&& ~~~W64 63 : w64) =
      W64 (paddedLen size : Int) := by
    rw [show (W64 63 : w64) = 63#64 from rfl, andNot63]
    apply BitVec.eq_of_toNat_eq
    simp only [paddedLen, W64, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_sub,
      BitVec.toNat_add, BitVec.toNat_ofInt]
    norm_num
    omega
  simp only [hmask]
  ihave %Hbl := array_len _ _ _ _ $$ buf
  have hbl : bufl.length = 640 := by omega
  have hsz : sint.Z (W64 (size : Int)) = (size : Int) := by
    have : (size : Int) < 2 ^ 63 := by omega
    word
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hsz]; omega, by rw [hsz]; omega⟩), hsz]
  wp_apply crypto.sha1.wp_store_array_elem (t := go.byte) _ 640 bufl size (by omega) (W8 128)
    $$ [buf] as buf
  · iexact buf
  have e1 : (W64 (size : Int) + W64 1 : w64) = W64 ((size + 1 : Nat) : Int) := by
    simp only [W64, Nat.cast_add, Nat.cast_one, BitVec.ofInt_add]
  have e2 : (W64 (paddedLen size : Int) - W64 8 : w64) =
      W64 ((paddedLen size - 8 : Nat) : Int) := by
    have : ((paddedLen size : Nat) : Int) < 2 ^ 63 := by omega
    have h8 : 8 ≤ paddedLen size := by omega
    apply BitVec.eq_of_toNat_eq
    simp only [W64, BitVec.toNat_sub, BitVec.toNat_ofInt]
    push_cast [h8]
    omega
  have z1 : sint.Z (W64 ((size + 1 : Nat) : Int)) = ((size + 1 : Nat) : Int) := by
    have : ((size + 1 : Nat) : Int) < 2 ^ 63 := by omega
    word
  have z2 : sint.Z (W64 ((paddedLen size - 8 : Nat) : Int)) = ((paddedLen size - 8 : Nat) : Int) := by
    have : ((paddedLen size - 8 : Nat) : Int) < 2 ^ 63 := by omega
    word
  rw [e1, e2, ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [z1]; omega, by rw [z1, z2]; omega,
    by rw [z2]; omega⟩), show (W64 640 : w64) = W64 ((640 : Nat) : Int) from rfl]
  have c1 := wpClearWindow (GF := GF) (t.[hasher, go!"buf"]) 640 (size + 1) (paddedLen size - 8)
    (bufl.set size (W8 128)) (by simp [hbl]) (by omega) (by omega) (by norm_num)
  wp_apply c1 $$ [buf] as buf
  · iexact buf
  have h8 : 8 ≤ paddedLen size := by omega
  have zP : sint.Z (W64 ((paddedLen size : Nat) : Int)) = ((paddedLen size : Nat) : Int) := by
    have : ((paddedLen size : Nat) : Int) < 2 ^ 63 := by omega
    word
  rw [e2, ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [z2]; omega, by rw [z2, zP]; omega,
    by rw [zP]; omega⟩), z2]
  wp_auto
  wp_method_call
  wp_auto
  set B2 := List.take (size + 1) (bufl.set size (W8 128)) ++
    List.replicate (paddedLen size - 8 - (size + 1)) (W8 0) ++
    List.drop (paddedLen size - 8) (bufl.set size (W8 128)) with hB2
  have c2 := wpPutUint64At (GF := GF) (zero_val _) (t.[hasher, go!"buf"]) 640 (paddedLen size - 8)
    B2 ((W64 64 + W64 (size : Int)) * W64 8) (by omega) (by norm_num)
  simp only [Nat.sub_add_cancel h8, Nat.cast_ofNat] at c2
  wp_apply c2 $$ [buf] as buf
  · iexact buf
  have hv : ((W64 64 + W64 (size : Int)) * W64 8 : w64).toNat = (64 + size) * 8 := by
    simp only [W64, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofInt]
    norm_num
    omega
  have hfin : List.take (paddedLen size - 8) B2 ++
      ofU8 (BtcLean.Shrincs.toBytesBE 8 ((W64 64 + W64 (size : Int)) * W64 8 : w64).toNat) ++
      List.drop (paddedLen size) B2 =
      List.take size bufl ++ padTail size ++ List.drop (paddedLen size) bufl := by
    have hs : size < bufl.length := by omega
    have t1 : List.take (size + 1) (bufl.set size (W8 128)) = List.take size bufl ++ [W8 128] := by
      rw [List.take_add_one, List.take_set_of_le (by omega)]
      simp [hs]
    have t2 : List.drop (paddedLen size - 8) (bufl.set size (W8 128)) =
        List.drop (paddedLen size - 8) bufl := by
      exact List.drop_set_of_lt (by omega)
    set A := List.take size bufl ++ [W8 128] ++
      List.replicate (paddedLen size - 8 - (size + 1)) (W8 0) with hA
    have hl1 : A.length = paddedLen size - 8 := by
      simp only [hA, List.length_append, List.length_take, List.length_singleton,
        List.length_replicate]
      omega
    have hB : B2 = A ++ List.drop (paddedLen size - 8) bufl := by rw [hB2, t1, t2]
    have e3 : List.take (paddedLen size - 8) B2 = A := by
      rw [hB, ← hl1, List.take_left']; rfl
    have e4 : List.drop (paddedLen size) B2 = List.drop (paddedLen size) bufl := by
      rw [hB, List.drop_append, List.drop_eq_nil_of_le (by omega), hl1,
        List.drop_drop, List.nil_append]
      congr 1
      omega
    rw [e3, e4, hv, hA]
    simp only [padTail, List.append_assoc, List.cons_append, List.nil_append]
    rw [show paddedLen size - 8 - (size + 1) = paddedLen size - size - 9 by omega]
  rw [hfin]
  iapply HΦ
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · ipureintro; exact hbl


/-- **`finish` hashes the midstate's prefix and the first `size` buffer
bytes.** With `t.w`, `t.restore` and `t.save` the same SHA-256 digest, the
midstate holding the marshaled state of a digest that has absorbed the 64-byte
`pre`, and the unmarshal and append contracts, `t.finish(size)` for `size` at
most 582 returns the first 16 bytes of `SHA-256(pre ++ buf[:size])`.
Afterwards the interfaces and the midstate are unchanged, the buffer's first
`size` bytes are unchanged, and the digest has absorbed some message. -/
theorem wpFinish (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (HA : AppendContract (GF := GF))
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs pre : List w8) (size : Nat)
    (hf : DigestFields v ii) (hms : marshaled pre v.midstate'.arr) (hpre : pre.length = 64)
    (hsize : size ≤ 582) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs : IProp GF) }}
      (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"finish")) (Val #(W64 (size : Int))))
    {{ RET #(array.mk 16 ((ofU8 (BtcLean.Sha256.sha256
          (toU8 (pre ++ v.buf'.arr.take size)))).take 16) : GoArray w8 16);
        (∃ (bf : GoArray w8 640) (st : GoArray w8 108), t ↦ { v with buf' := bf, state' := st } ∗
          ⌜bf.arr.take size = v.buf'.arr.take size⌝) ∗
        ∃ bs', sha256Digest ii bs' }} := by
  have := K.hasher_type; have := KS.digest_type; have := KS.hash_type
  have := K.binaryUnmarshaler_type; have := K.node_type; have := K.binaryAppender_type
  obtain ⟨vw, vr, vs, ⟨ml⟩, ⟨bufl⟩, vst⟩ := v
  obtain ⟨hw, hr, hs⟩ := hf
  simp only at hw hr hs hms ⊢
  subst hw hr hs
  iintro %Φ ⟨#Hpkg, Ht, Hdig⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wpPad K t _ size hsize $$ [Ht] as ⟨Ht, %hbl⟩
  · iexact Ht
  simp only at hbl
  icases Hdig with ⟨%p, %d, %Hii, Hp, %Hd⟩
  subst Hii
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  ihave %Hml := array_len _ _ _ _ $$ midstate
  ihave %Hbl := array_len _ _ _ _ $$ buf
  have wm := array_window (V := w8) (GF := GF) (t.[hasher, go!"midstate"]) 108 0 108 ml
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  have hml : ml.length = 108 := by omega
  simp only [Nat.cast_ofNat, Nat.cast_zero, List.drop_zero, Nat.sub_zero, List.take_zero,
    List.nil_append, List.take_of_length_le (le_of_eq hml), List.drop_of_length_le (le_of_eq hml),
    List.append_nil] at wm
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  icases wm $$ midstate with ⟨Hms, Hmw⟩
  wp_apply HU p d pre ml _ (DFrac.own 1) Hd.2.2 hms $$ [Hp Hms] as ⟨%d1, Hp, %Hd1, Hms⟩
  · iframe
  ihave midstate := Hmw $$ %ml %hml Hms
  have hP : paddedLen size ≤ 640 ∧ size + 9 ≤ paddedLen size ∧ paddedLen size % 64 = 0 := by
    simp only [paddedLen]; omega
  set B := List.take size bufl ++ padTail size ++ List.drop (paddedLen size) bufl with hB
  have hBl : B.length = 640 := by
    simp only [hB, List.length_append, List.length_take, List.length_drop, padTail_length]; omega
  have hBw : B.take (paddedLen size) = List.take size bufl ++ padTail size := by
    rw [hB, List.take_append_of_le_length (by simp [padTail_length]; omega),
      List.take_of_length_le (by simp [padTail_length]; omega)]
  have hPz : sint.Z (W64 ((paddedLen size : Nat) : Int)) = ((paddedLen size : Nat) : Int) := by
    have : ((paddedLen size : Nat) : Int) < 2 ^ 63 := by omega
    word
  rw [show sint.Z (W64 0) = (0 : Int) from rfl, ite_eq_left_of_eq_true _ _
    (eq_true ⟨le_refl _, by rw [hPz]; omega, by rw [hPz]; omega⟩)]
  have wb := array_window (V := w8) (GF := GF) (t.[hasher, go!"buf"]) 640 0 (paddedLen size) B
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, List.drop_zero, Nat.sub_zero, hBw] at wb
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
  ihave buf := Hbw $$ %_ %(by simp [padTail_length]; omega) Hbs
  icases Hdig with ⟨%p', %d2, %Hii, Hp, %Hd2⟩
  simp only [GoInterfaceOk.mk.injEq, _root_.true_and] at Hii
  have hpq : p = p' := go.intoVal_inj Hii
  subst hpq
  have hBB : List.take 0 B ++ (List.take size bufl ++ padTail size) ++
      List.drop (paddedLen size) B = B := by
    rw [← hBw, List.take_zero, List.nil_append, List.take_append_drop]
  rw [hBB]
  wp_auto
  ihave Hst := array_emptySlice (GF := GF) (t.[hasher, go!"state"]) 108 (by norm_num) vst $$ state
  icases Hst with ⟨Hsl, Hcap⟩
  have hm64 : (pre ++ (List.take size bufl ++ padTail size)).length % 64 = 0 := by
    simp only [List.length_append, List.length_take, padTail_length, hpre]
    omega
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  wp_apply HA p d2 _ _ [] Hd2 hm64 $$ [Hp Hsl Hcap] as %sv ⟨%ms, Hp, Hs, Hc, %Hms, Hu⟩
  · iframe
  ihave %Hsl := ownSlice_len _ _ _ $$ Hs
  ihave %Hsw := ownSliceCap_wf _ _ $$ Hc
  simp only [List.nil_append] at Hsl ⊢
  have hdl : (TxscriptHash.S256.digestBytes (TxscriptHash.S256.compressAll TxscriptHash.S256.init
      (pre ++ (List.take size bufl ++ padTail size)))).length = 32 := by
    simp [TxscriptHash.S256.digestBytes, crypto.sha1.bytes32]
  have hml36 : 36 ≤ ms.length := by
    have := congrArg List.length Hms
    rw [hdl, List.length_take, List.length_drop] at this
    omega
  have hlen : sint.Z sv.len = (ms.length : Int) := by
    have : sint.nat sv.len = ms.length := Hsl.1.symm
    rw [← this]; have := Hsl.2; word
  rw [show sint.Z (W64 4) = (4 : Int) from rfl, ite_eq_left_of_eq_true _ _
    (eq_true ⟨by norm_num, by rw [hlen]; omega, Hsw.2⟩)]
  have hsp := ownSlice_split_all (V := w8) (GF := GF) (W64 4) sv (DFrac.own 1) ms
    ⟨by decide, by rw [hlen, show sint.Z (W64 4) = (4 : Int) from rfl]; omega⟩
  icases hsp.1 $$ Hs with ⟨Hs1, Hs2⟩
  have wo := array_window (V := w8) (GF := GF) out_ptr 16 0 16 (zero_val (GoArray w8 16)).arr
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wo
  rw [show sint.Z (W64 0) = (0 : Int) from rfl]
  icases wo $$ out with ⟨Hos, How⟩
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hos Hs2] as %n ⟨%Hn, Hos, Hs2⟩
  · iframe
  have h4 : sint.nat (W64 4) = 4 := rfl
  have hz16 : (zero_val (GoArray w8 16)).arr = List.replicate 16 (W8 0) := rfl
  have hos : List.take (List.take 16 (List.replicate 16 (W8 0))).length (List.drop 4 ms) ++
      List.drop (List.drop 4 ms).length (List.take 16 (List.replicate 16 (W8 0))) =
      List.take 16 (List.drop 4 ms) := by
    simp only [List.take_replicate, List.length_replicate, List.drop_replicate,
      List.length_drop, Nat.min_self]
    rw [show 16 - (ms.length - 4) = 0 by omega]
    simp
  rw [h4, hz16, hos]
  ihave Hout := How $$ %_ %(by simp; omega) Hos
  ihave Hs := hsp.2 $$ [Hs1 Hs2]
  · iframe
  ihave Hst := Hu $$ [Hs Hc]
  · iframe
  ihave Hst := emptySlice_array (GF := GF) (t.[hasher, go!"state"]) 108 (by norm_num) $$ Hst
  icases Hst with ⟨%st, Hst⟩
  wp_auto
  have hfin : List.take 0 (List.replicate 16 (W8 0)) ++ List.take 16 (List.drop 4 ms) ++
      List.drop 16 (List.replicate 16 (W8 0)) =
      List.take 16 (ofU8 (BtcLean.Sha256.sha256 (toU8 (pre ++ List.take size bufl)))) := by
    have hbl' : (List.take size bufl).length = size := by simp; omega
    have h1 : List.take 16 (List.drop 4 ms) = List.take 16 (List.take 32 (List.drop 4 ms)) := by
      rw [List.take_take]; rfl
    simp only [List.take_zero, List.nil_append, List.drop_replicate, show 16 - 16 = 0 from rfl,
      List.replicate_zero, List.append_nil]
    rw [h1, Hms, ← List.append_assoc, show padTail size = padTail (List.take size bufl).length by
      rw [hbl'], digest_padded _ _ hpre (by omega),
      ← TxscriptCrypto.ofU8_toU8 (pre ++ List.take size bufl), sha256_go,
      TxscriptCrypto.toU8_ofU8]
  have hBs : (array.mk 640 B : GoArray w8 640).arr.take size = List.take size bufl := by
    show B.take size = _
    rw [hB, List.append_assoc, List.take_append_of_le_length (by simp; omega),
      List.take_of_length_le (by simp)]
  rw [hfin]
  iapply HΦ
  isplitr [Hp]
  · iexists array.mk 640 B, st
    isplitl
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    · ipureintro; exact hBs
  · iexists _, p, d2
    iframe
    ipureintro; exact ⟨rfl, Hd2⟩


/-- **`tweak` hashes the address and the message after the midstate's
prefix.** With `t.w`, `t.restore` and `t.save` the same SHA-256 digest, the
midstate holding the marshaled state of a digest that has absorbed the 64-byte
`pre`, and the unmarshal and append contracts, `t.tweak(adrs, m)` for a
22-byte address array and a slice of at most 560 bytes returns the first 16
bytes of `SHA-256(pre ++ adrs ++ m)`. Afterwards only the hasher's buffer and
state have changed, the digest has absorbed some message, and the address and
the message are given back. -/
theorem wpTweak (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (HA : AppendContract (GF := GF))
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs pre : List w8)
    (adrs : Loc) (a : List w8) (da : DFrac) (msl : GoSlice) (mb : List w8) (dm : DFrac)
    (hf : DigestFields v ii) (hms : marshaled pre v.midstate'.arr) (hpre : pre.length = 64)
    (ha : a.length = 22) (hmb : mb.length ≤ 560) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs ∗
        adrs ↦{da} (array.mk 22 a : GoArray w8 22) ∗ msl ↦*{dm} mb : IProp GF) }}
      (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"tweak")) (Val #adrs))
        (Val #msl))
    {{ RET #(array.mk 16 ((ofU8 (BtcLean.Sha256.sha256 (toU8 (pre ++ a ++ mb)))).take 16) :
          GoArray w8 16);
        (∃ (bf : GoArray w8 640) (st : GoArray w8 108), t ↦ { v with buf' := bf, state' := st }) ∗
        (∃ bs', sha256Digest ii bs') ∗
        adrs ↦{da} (array.mk 22 a : GoArray w8 22) ∗ msl ↦*{dm} mb }} := by
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Ht, Hdig, Ha, Hm⟩ HΦ
  wp_method_call
  wp_call
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  wp_auto
  obtain ⟨vw, vr, vs, vm, ⟨bufl⟩, vst⟩ := v
  ihave %Hbl := array_len _ _ _ _ $$ buf
  have hbl : bufl.length = 640 := by omega
  ihave %Hml := ownSlice_len $$ Hm
  have wb := array_window (V := w8) (GF := GF) (t.[hasher, go!"buf"]) 640 0 640 bufl
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  have wa := array_window (V := w8) (GF := GF) adrs 22 0 22 a da (by omega) (by omega)
    (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wb wa
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wb $$ buf with ⟨Hbs, Hbw⟩
  icases wa $$ Ha with ⟨Has, Haw⟩
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hbs Has] as %n ⟨%Hn, Hbs, Has⟩
  · iframe
  have hc1 : List.take (List.take 640 bufl).length (List.take 22 a) ++
      List.drop (List.take 22 a).length (List.take 640 bufl) = a ++ bufl.drop 22 := by
    rw [List.take_of_length_le (l := bufl) (by omega), List.take_of_length_le (l := a) (by omega),
      List.take_of_length_le (by omega), ha]
  simp only [hc1]
  ihave Hbuf := Hbw $$ %_ %(by simp; omega) Hbs
  ihave Ha := Haw $$ %_ %(by simp; omega) Has
  have hb1 : List.take 0 bufl ++ (a ++ List.drop 22 bufl) ++ List.drop 640 bufl =
      a ++ List.drop 22 bufl := by
    rw [show List.drop 640 bufl = [] from List.drop_of_length_le (by omega)]; simp
  have ha1 : List.take 0 a ++ List.take 22 a ++ List.drop 22 a = a := by simp
  simp only [hb1, ha1]
  have wb2 := array_window (V := w8) (GF := GF) (t.[hasher, go!"buf"]) 640 22 640
    (a ++ List.drop 22 bufl) (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat] at wb2
  rw [show sint.Z (W64 22) = ((22 : Nat) : Int) from rfl]
  icases wb2 $$ Hbuf with ⟨Hbs, Hbw⟩
  wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hbs Hm] as %n2 ⟨%Hn2, Hbs, Hm⟩
  · iframe
  have hd22 : List.drop 22 (a ++ List.drop 22 bufl) = List.drop 22 bufl := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  have ht618 : List.take (640 - 22) (List.drop 22 bufl) = List.drop 22 bufl :=
    List.take_of_length_le (by simp; omega)
  have hc2 : List.take (List.take (640 - 22) (List.drop 22 (a ++ List.drop 22 bufl))).length mb ++
      List.drop mb.length (List.take (640 - 22) (List.drop 22 (a ++ List.drop 22 bufl))) =
      mb ++ List.drop (22 + mb.length) bufl := by
    rw [hd22, ht618, List.take_of_length_le (by simp; omega), List.drop_drop]
  simp only [hc2]
  ihave Hbuf := Hbw $$ %_ %(by simp; omega) Hbs
  have hc3 : List.take 22 (a ++ List.drop 22 bufl) ++ (mb ++ List.drop (22 + mb.length) bufl) ++
      List.drop 640 (a ++ List.drop 22 bufl) = a ++ mb ++ List.drop (22 + mb.length) bufl := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_of_length_le (l := a ++ _) (by simp; omega)]
    simp
  simp only [hc3]
  wp_auto
  have hsz : (W64 22 + msl.len : w64) = W64 (((22 + mb.length : Nat)) : Int) := by
    have h1 := Hml.1
    have h2 := Hml.2
    simp only [sint.nat] at h1
    apply BitVec.eq_of_toInt_eq
    have : ((22 + mb.length : Nat) : Int) < 2 ^ 63 := by omega
    word
  rw [hsz]
  wp_apply wpFinish K KS E marshaled HU HA t
      ⟨vw, vr, vs, vm, array.mk 640 (a ++ mb ++ List.drop (22 + mb.length) bufl), vst⟩ ii bs pre
      (22 + mb.length) hf hms hpre (by omega) $$ [Hdig w restore save midstate Hbuf state]
    as ⟨⟨%bf, %st, Ht, -⟩, Hdig⟩
  · iframe
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  have hpre' : List.take (22 + mb.length) (a ++ mb ++ List.drop (22 + mb.length) bufl) = a ++ mb := by
    rw [show 22 + mb.length = (a ++ mb).length by simp; omega, List.take_left]
  rw [hpre', List.append_assoc]
  iapply HΦ
  iframe


/-- **`f` is the spec's `F`.** With `t.w`, `t.restore` and `t.save` the
same SHA-256 digest, the midstate holding the marshaled state of a digest that
has absorbed `pkSeed ++ 0^48`, and the unmarshal and append contracts,
`t.f(adrs, m)` for an address array holding `adr.toBytes` and a node
holding the 16 bytes `m1` returns `BtcLean.Shrincs.hashF pkSeed adr m1`. Afterwards only the
hasher's buffer and state have changed, the digest has absorbed some message,
and the address and the node are given back. -/
theorem wpF (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (HA : AppendContract (GF := GF))
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs : List w8)
    (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (m : Loc) (m1 : List UInt8) (dm : DFrac) (hf : DigestFields v ii)
    (hms : marshaled (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) v.midstate'.arr)
    (hpk : pkSeed.length = 16) (hm1 : m1.length = 16) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) : IProp GF) }}
      (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"f")) (Val #adrs)) (Val #m))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.hashF pkSeed adr m1)) : GoArray w8 16);
        (∃ (bf : GoArray w8 640) (st : GoArray w8 108), t ↦ { v with buf' := bf, state' := st }) ∗
        (∃ bs', sha256Digest ii bs') ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) }} := by
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Ht, Hdig, Ha, Hm⟩ HΦ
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
  wp_apply wpTweak K KS E marshaled HU HA t v ii bs _ adrs (ofU8 adr.toBytes) da _
      (ofU8 m1) dm hf hms (seedBlock_length pkSeed hpk)
      (by simp [BtcLean.Shrincs.Address.toBytes_length]) (by omega)
      $$ [Hdig Ht Ha Hms1] as ⟨Ht, Hdig, Ha, Hms1⟩
  · iframe
  ihave Hm := Hmw $$ %_ %hl Hms1
  have hm' : List.take 0 (ofU8 m1) ++ ofU8 m1 ++ List.drop 16 (ofU8 m1) = ofU8 m1 := by
    rw [List.drop_of_length_le (by omega)]; simp
  rw [tweak_bytes, hm', show (BtcLean.Sha256.sha256
    (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ m1)).take 16 =
      BtcLean.Shrincs.hashF pkSeed adr m1 from rfl]
  iapply HΦ
  iframe


/-- **`prf` is the spec's `PRF`.** With `t.w`, `t.restore` and `t.save` the
same SHA-256 digest, the midstate holding the marshaled state of a digest that
has absorbed `pkSeed ++ 0^48`, and the unmarshal and append contracts,
`t.prf(adrs, m)` for an address array holding `adr.toBytes` and a node
holding the 16 bytes `m1` returns `BtcLean.Shrincs.prf pkSeed m1 adr`. Afterwards only the
hasher's buffer and state have changed, the digest has absorbed some message,
and the address and the node are given back. -/
theorem wpPrf (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (HA : AppendContract (GF := GF))
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs : List w8)
    (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (m : Loc) (m1 : List UInt8) (dm : DFrac) (hf : DigestFields v ii)
    (hms : marshaled (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) v.midstate'.arr)
    (hpk : pkSeed.length = 16) (hm1 : m1.length = 16) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) : IProp GF) }}
      (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"prf")) (Val #adrs)) (Val #m))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.prf pkSeed m1 adr)) : GoArray w8 16);
        (∃ (bf : GoArray w8 640) (st : GoArray w8 108), t ↦ { v with buf' := bf, state' := st }) ∗
        (∃ bs', sha256Digest ii bs') ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        m ↦{dm} (array.mk 16 (ofU8 m1) : GoArray w8 16) }} := by
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Ht, Hdig, Ha, Hm⟩ HΦ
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
  wp_apply wpTweak K KS E marshaled HU HA t v ii bs _ adrs (ofU8 adr.toBytes) da _
      (ofU8 m1) dm hf hms (seedBlock_length pkSeed hpk)
      (by simp [BtcLean.Shrincs.Address.toBytes_length]) (by omega)
      $$ [Hdig Ht Ha Hms1] as ⟨Ht, Hdig, Ha, Hms1⟩
  · iframe
  ihave Hm := Hmw $$ %_ %hl Hms1
  have hm' : List.take 0 (ofU8 m1) ++ ofU8 m1 ++ List.drop 16 (ofU8 m1) = ofU8 m1 := by
    rw [List.drop_of_length_le (by omega)]; simp
  rw [tweak_bytes, hm', show (BtcLean.Sha256.sha256
    (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ m1)).take 16 =
      BtcLean.Shrincs.prf pkSeed m1 adr from rfl]
  iapply HΦ
  iframe


/-- **`h2` is the spec's `H`.** With `t.w`, `t.restore` and `t.save` the same
SHA-256 digest, the midstate holding the marshaled state of a digest that has
absorbed `pkSeed ++ 0^48`, and the unmarshal and append contracts,
`t.h2(adrs, left, right)` for an address array holding `adr.toBytes` and nodes
holding the 16 bytes `l1` and `r1` returns `hashH pkSeed adr (l1 ++ r1)`.
Afterwards only the hasher's buffer and state have changed, the digest has
absorbed some message, and the address and the nodes are given back. -/
theorem wpH2 (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (HA : AppendContract (GF := GF))
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs : List w8)
    (pkSeed : List UInt8) (adrs : Loc) (adr : BtcLean.Shrincs.Address) (da : DFrac)
    (left right : Loc) (l1 r1 : List UInt8) (dl dr : DFrac) (hf : DigestFields v ii)
    (hms : marshaled (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) v.midstate'.arr)
    (hpk : pkSeed.length = 16) (hl1 : l1.length = 16) (hr1 : r1.length = 16) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        left ↦{dl} (array.mk 16 (ofU8 l1) : GoArray w8 16) ∗
        right ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) : IProp GF) }}
      (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"h2")) (Val #adrs))
        (Val #left)) (Val #right))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.hashH pkSeed adr (l1 ++ r1))) : GoArray w8 16);
        (∃ (bf : GoArray w8 640) (st : GoArray w8 108), t ↦ { v with buf' := bf, state' := st }) ∗
        (∃ bs', sha256Digest ii bs') ∗
        adrs ↦{da} (array.mk 22 (ofU8 adr.toBytes) : GoArray w8 22) ∗
        left ↦{dl} (array.mk 16 (ofU8 l1) : GoArray w8 16) ∗
        right ↦{dr} (array.mk 16 (ofU8 r1) : GoArray w8 16) }} := by
  have := K.hasher_type; have := K.node_type; have := K.address_type
  iintro %Φ ⟨#Hpkg, Ht, Hdig, Ha, Hl, Hr⟩ HΦ
  wp_method_call
  wp_call
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  iStructNamed Ht
  wp_auto
  obtain ⟨vw, vr, vs, vm, ⟨bufl⟩, vst⟩ := v
  ihave %Hbl := array_len _ _ _ _ $$ buf
  have hbl : bufl.length = 640 := by omega
  have hA : (ofU8 adr.toBytes).length = 22 := by
    simp [BtcLean.Shrincs.Address.toBytes_length]
  have hL : (ofU8 l1).length = 16 := by simp [hl1]
  have hR' : (ofU8 r1).length = 16 := by simp [hr1]
  have c1 := wpCopyArrayInto (GF := GF) (t.[hasher, go!"buf"]) 640 0 bufl adrs 22
    (ofU8 adr.toBytes) da hbl hA (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at c1
  wp_apply c1 $$ [buf Ha] as %r1' ⟨buf, Ha⟩
  · iframe
  set B1 := List.take 0 bufl ++ ofU8 adr.toBytes ++ List.drop (0 + 22) bufl with hB1
  have hB1l : B1.length = 640 := by simp [hB1, hA]; omega
  have c2 := wpCopyArrayInto (GF := GF) (t.[hasher, go!"buf"]) 640 22 B1 left 16
    (ofU8 l1) dl hB1l hL (by omega) (by norm_num)
  simp only [Nat.cast_ofNat] at c2
  wp_apply c2 $$ [buf Hl] as %r2' ⟨buf, Hl⟩
  · iframe
  set B2 := List.take 22 B1 ++ ofU8 l1 ++ List.drop (22 + 16) B1 with hB2
  have hB2l : B2.length = 640 := by simp [hB2, hB1l, hL]
  have c3 := wpCopyArrayInto (GF := GF) (t.[hasher, go!"buf"]) 640 38 B2 right 16
    (ofU8 r1) dr hB2l hR' (by omega) (by norm_num)
  simp only [Nat.cast_ofNat] at c3
  wp_apply c3 $$ [buf Hr] as %r3' ⟨buf, Hr⟩
  · iframe
  set B3 := List.take 38 B2 ++ ofU8 r1 ++ List.drop (38 + 16) B2 with hB3
  rw [show (W64 54 : w64) = W64 ((54 : Nat) : Int) from rfl]
  wp_apply wpFinish K KS E marshaled HU HA t ⟨vw, vr, vs, vm, array.mk 640 B3, vst⟩ ii bs _ 54
      hf hms (seedBlock_length pkSeed hpk) (by norm_num)
      $$ [Hdig w restore save midstate buf state]
    as ⟨⟨%bf, %st, Ht, -⟩, Hdig⟩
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
  rw [h54', tweak_bytes, show (BtcLean.Sha256.sha256
    (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ adr.toBytes ++ (l1 ++ r1))).take 16 =
      BtcLean.Shrincs.hashH pkSeed adr (l1 ++ r1) from rfl]
  iapply HΦ
  iframe


/-- **`fChain` runs the spec's `F` chain.** With `t.w`, `t.restore` and
`t.save` the same SHA-256 digest, the midstate holding the marshaled state of a
digest that has absorbed `pkSeed ++ 0^48`, and the unmarshal and append
contracts, `t.fChain(adrs, x, start, stop)` for a 22-byte address array `a`
whose step-`j` address `adrOf j` is `a` with its last word set to `j`, and a
16-byte node `x`, returns `stop - start` steps of `hashF pkSeed (adrOf j)` from
`x`, starting at step `start`. Afterwards only the hasher's buffer and state
have changed, the digest has absorbed some message, and the address is given
back. -/
theorem wpFChain (K : ShrincsCode) (KS : Sha256Code) (E : GenericSha256Executed)
    (marshaled : List w8 → List w8 → Prop) (HU : UnmarshalContract (GF := GF) marshaled)
    (HA : AppendContract (GF := GF))
    (t : Loc) (v : hasher) (ii : GoInterfaceOk) (bs : List w8)
    (pkSeed : List UInt8) (adrs : Loc) (a : List UInt8) (da : DFrac)
    (adrOf : Nat → BtcLean.Shrincs.Address)
    (hadr : ∀ j, j < 2 ^ 32 → (adrOf j).toBytes = a.take 18 ++ BtcLean.Shrincs.toBytesBE 4 j)
    (x : List UInt8) (start stop : w32) (hf : DigestFields v ii)
    (hms : marshaled (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48)) v.midstate'.arr)
    (hpk : pkSeed.length = 16) (ha : a.length = 22) (hx : x.length = 16) :
    {{ (sha256Pkg ∗ t ↦ v ∗ sha256Digest ii bs ∗
        adrs ↦{da} (array.mk 22 (ofU8 a) : GoArray w8 22) : IProp GF) }}
      (App (App (App (App (Val (t @!! go.GoType.PointerType hasher.ty @!! go!"fChain"))
        (Val #adrs)) (Val #(array.mk 16 (ofU8 x) : GoArray w8 16))) (Val #start)) (Val #stop))
    {{ RET #(array.mk 16 (ofU8 (BtcLean.Shrincs.chainSteps
          (fun j n => BtcLean.Shrincs.hashF pkSeed (adrOf j) n) x start.toNat
          (stop.toNat - start.toNat))) : GoArray w8 16);
        (∃ (bf : GoArray w8 640) (st : GoArray w8 108), t ↦ { v with buf' := bf, state' := st }) ∗
        (∃ bs', sha256Digest ii bs') ∗
        adrs ↦{da} (array.mk 22 (ofU8 a) : GoArray w8 22) }} := by
  have := K.hasher_type; have := KS.digest_type; have := KS.hash_type
  have := K.binaryUnmarshaler_type; have := K.node_type; have := K.binaryAppender_type
  have := K.address_type; have := K.bigEndian_type
  obtain ⟨vw, vr, vs, ⟨ml⟩, ⟨bufl⟩, vst⟩ := v
  obtain ⟨hw, hr, hs⟩ := hf
  simp only at hw hr hs hms ⊢
  subst hw hr hs
  have hpre := seedBlock_length pkSeed hpk
  have hA : (ofU8 a).length = 22 := by simp [ha]
  iintro %Φ ⟨#Hpkg, Ht, Hdig, Ha⟩ HΦ
  wp_method_call
  wp_call
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  icases typedPointsto_split _ _ _ $$ Ht with Ht
  simp only [TypedPointsto.typedPointstoDef]
  icases Ht with ⟨w, restore, save, midstate, buf, state, -⟩
  iNamed
  ihave %Hbl := array_len _ _ _ _ $$ buf
  have hbl : bufl.length = 640 := by omega
  wp_auto
  have c1 := wpCopyArrayInto (GF := GF) (t.[hasher, go!"buf"]) 640 0 bufl adrs 22
    (ofU8 a) da hbl hA (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at c1
  wp_apply c1 $$ [buf Ha] as %r1' ⟨buf, Ha⟩
  · iframe
  set B1 := List.take 0 bufl ++ ofU8 a ++ List.drop (0 + 22) bufl with hB1
  have hB1l : B1.length = 640 := by simp [hB1, hA]; omega
  rw [show (W64 38 : w64) = W64 ((38 : Nat) : Int) from rfl]
  wp_apply wpPad K t ⟨_, _, _, ⟨ml⟩, array.mk 640 B1, vst⟩ 38 (by norm_num)
    $$ [w restore save midstate buf state] as ⟨Ht, -⟩
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  icases typedPointsto_split _ _ _ $$ Ht with Ht
  simp only [TypedPointsto.typedPointstoDef]
  icases Ht with ⟨w, restore, save, midstate, buf, state, -⟩
  iNamed
  wp_auto
  have hp38 : paddedLen 38 = 64 := rfl
  set step : Nat → List UInt8 → List UInt8 := fun j n =>
    BtcLean.Shrincs.hashF pkSeed (adrOf j) n with hstep
  have hlen : ∀ k, (BtcLean.Shrincs.chainSteps step x start.toNat k).length = 16 := fun k =>
    BtcLean.Shrincs.chainSteps_length _ (fun _ _ _ => BtcLean.Shrincs.hashF_length ..) x hx _ _
  icases Hdig with ⟨%p, %d, %Hii, Hp, %Hd⟩
  subst Hii
  set B2 := List.take 38 B1 ++ padTail 38 ++ List.drop (paddedLen 38) B1 with hB2
  have hB1t : (List.take 38 B1).length = 38 := by simp; omega
  have hB2a : B2.length = 640 := by simp [hB2, padTail_length, hp38]; omega
  have hB2b : B2.take 18 = (ofU8 a).take 18 := by
    rw [hB2, List.append_assoc, List.take_append_of_le_length (by omega), List.take_take,
      show min 18 38 = 18 from rfl, hB1, List.take_zero, List.nil_append,
      List.take_append_of_le_length (by omega)]
  have hB2c : (B2.drop 38).take 26 = padTail 38 := by
    rw [hB2, List.append_assoc, List.drop_left' hB1t,
      List.take_left' (by simp [padTail_length, hp38])]
  ihave IH : iprop(∃ (j : w32) (bufc : List w8) (st : GoArray w8 108) (d : Digest) (m : List w8),
      "j" ∷ j_ptr ↦ j ∗
      "x" ∷ x_ptr ↦ (array.mk 16 (ofU8 (BtcLean.Shrincs.chainSteps step x start.toNat
        (j.toNat - start.toNat))) : GoArray w8 16) ∗
      "buf" ∷ t.[hasher, go!"buf"] ↦ (array.mk 640 bufc : GoArray w8 640) ∗
      "state" ∷ t.[hasher, go!"state"] ↦ st ∗
      "Hp" ∷ p ↦ d ∗
      "%Hdm" ∷ ⌜absorbed d m⌝ ∗
      "%Hb" ∷ ⌜bufc.length = 640 ∧ bufc.take 18 = (ofU8 a).take 18 ∧
        (bufc.drop 38).take 26 = padTail 38⌝ ∗
      "%Hj" ∷ ⌜start.toNat ≤ j.toNat ∧ (j.toNat ≤ stop.toNat ∨ j = start)⌝) $$ [j x buf state Hp]
  · iexists start, B2, vst, d, bs
    iframe
    simp only [Nat.sub_self]
    iframe
    ipureintro
    exact ⟨Hd, ⟨hB2a, hB2b, hB2c⟩, le_refl _, Or.inr trivial⟩
  ihave #Hle := bigEndian_global (zero_val _) K.bigEndian_nonnull
  wp_for IH
  by_cases hlt : uint.Z j < uint.Z stop
  · have hjs : j.toNat < stop.toNat := by simpa [uint.Z] using hlt
    simp only [hlt, decide_true, ↓reduceIte]
    obtain ⟨hbl', hb18, hb38⟩ := Hb
    set xj := BtcLean.Shrincs.chainSteps step x start.toNat (j.toNat - start.toNat) with hxj
    have hxjl : xj.length = 16 := hlen _
    wp_auto
    wp_method_call
    wp_auto
    have c2 := wpPutUint32At (GF := GF) (zero_val _) (t.[hasher, go!"buf"]) 640 18 bufc j
      (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.reduceAdd] at c2
    rw [show sint.Z (W64 18) = (18 : Int) from rfl]
    wp_apply c2 $$ [buf] as buf
    · iexact buf
    set B3 := List.take 18 bufc ++ ofU8 (BtcLean.Shrincs.toBytesBE 4 j.toNat) ++
      List.drop (18 + 4) bufc with hB3
    have hB3l : B3.length = 640 := by
      simp [hB3, BtcLean.Shrincs.toBytesBE_length]; omega
    have hXl : (ofU8 xj).length = 16 := by simp [hxjl]
    have c3 := wpCopyArrayInto (GF := GF) (t.[hasher, go!"buf"]) 640 22 B3 x_ptr 16
      (ofU8 xj) (DFrac.own 1) hB3l hXl (by omega) (by norm_num)
    simp only [Nat.cast_ofNat] at c3
    wp_apply c3 $$ [buf x] as %r3 ⟨buf, x⟩
    · iframe
    set B4 := List.take 22 B3 ++ ofU8 xj ++ List.drop (22 + 16) B3 with hB4
    set msg := List.take 18 (ofU8 a) ++ ofU8 (BtcLean.Shrincs.toBytesBE 4 j.toNat) ++ ofU8 xj
      with hmsg
    have hmsgl : msg.length = 38 := by
      simp [hmsg, BtcLean.Shrincs.toBytesBE_length, hxjl, ha]
    have hB4l : B4.length = 640 := by simp [hB4, hB3l, hXl]
    have hB4w : B4.take 64 = msg ++ padTail 38 := by
      have e1 : List.take 22 B3 = List.take 18 (ofU8 a) ++ ofU8 (BtcLean.Shrincs.toBytesBE 4 j.toNat) := by
        rw [hB3, ← hb18, List.take_left' (by simp [BtcLean.Shrincs.toBytesBE_length]; omega)]
      have e2 : List.drop 38 B3 = List.drop 38 bufc := by
        rw [hB3, List.drop_append, List.drop_eq_nil_of_le (by simp [BtcLean.Shrincs.toBytesBE_length]),
          List.nil_append, List.drop_drop]
        simp [BtcLean.Shrincs.toBytesBE_length]
        omega
      rw [hB4, show 22 + 16 = 38 from rfl, e1, e2, ← hb38, hmsg]
      rw [List.take_append, List.take_of_length_le (by simp [BtcLean.Shrincs.toBytesBE_length, hxjl])]
      simp [BtcLean.Shrincs.toBytesBE_length, hxjl, List.take_take]
      omega
    -- Restore the midstate.
    ihave %Hml := array_len _ _ _ _ $$ midstate
    have hml : ml.length = 108 := by omega
    have wm := array_window (V := w8) (GF := GF) (t.[hasher, go!"midstate"]) 108 0 108 ml
      (DFrac.own 1) (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, List.drop_zero, Nat.sub_zero, List.take_zero,
      List.nil_append, List.take_of_length_le (le_of_eq hml), List.drop_of_length_le (le_of_eq hml),
      List.append_nil] at wm
    rw [show sint.Z (W64 0) = (0 : Int) from rfl]
    icases wm $$ midstate with ⟨Hms, Hmw⟩
    wp_apply HU p d _ ml _ (DFrac.own 1) Hdm.2.2 hms $$ [Hp Hms] as ⟨%d1, Hp, %Hd1, Hms⟩
    · iframe
    ihave midstate := Hmw $$ %ml %hml Hms
    -- Write the padded block.
    have wb := array_window (V := w8) (GF := GF) (t.[hasher, go!"buf"]) 640 0 64 B4
      (DFrac.own 1) (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, List.drop_zero, Nat.sub_zero, hB4w] at wb
    rw [show (W64 ((paddedLen 38 : Nat) : Int) : w64) = W64 64 from rfl,
      show sint.Z (W64 0) = (0 : Int) from rfl]
    icases wb $$ buf with ⟨Hbs, Hbw⟩
    wp_apply (TxscriptSighash.writeSpec_write (interface.mk (go.GoType.PointerType Digest.ty) #p)
        (sha256Digest (GF := GF) (interface.mk (go.GoType.PointerType Digest.ty) #p)) _ _ _ _)
        $$ [Hp Hbs] as ⟨Hdig, Hbs⟩
    · ihave #Hw := digestWriteSpec KS E (interface.mk (go.GoType.PointerType Digest.ty) #p) $$ Hpkg
      iframe Hw Hbs
      iexists p, d1
      iframe
      ipureintro; exact ⟨rfl, Hd1⟩
    ihave buf := Hbw $$ %_ %(by simp [padTail_length, hmsgl, hp38]) Hbs
    icases Hdig with ⟨%p', %d2, %Hii, Hp, %Hd2⟩
    simp only [GoInterfaceOk.mk.injEq, _root_.true_and] at Hii
    have hpq : p = p' := go.intoVal_inj Hii
    subst hpq
    have hBB : List.take 0 B4 ++ (msg ++ padTail 38) ++ List.drop 64 B4 = B4 := by
      rw [← hB4w, List.take_zero, List.nil_append, List.take_append_drop]
    rw [hBB]
    -- Serialize the state.
    ihave Hst := array_emptySlice (GF := GF) (t.[hasher, go!"state"]) 108 (by norm_num) st $$ state
    icases Hst with ⟨Hsl, Hcap⟩
    have hm64 : (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ (msg ++ padTail 38)).length % 64 = 0 := by
      simp only [List.length_append, padTail_length, hpre, hmsgl, hp38]
    wp_apply HA p d2 _ _ [] Hd2 hm64 $$ [Hp Hsl Hcap] as %sv ⟨%ms, Hp, Hs, Hc, %Hms, Hu⟩
    · iframe
    -- Copy the chaining words' first 16 bytes back into `x`.
    ihave %Hsl := ownSlice_len _ _ _ $$ Hs
    ihave %Hsw := ownSliceCap_wf _ _ $$ Hc
    simp only [List.nil_append] at Hsl ⊢
    have hdl : (TxscriptHash.S256.digestBytes (TxscriptHash.S256.compressAll TxscriptHash.S256.init
        (ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ (msg ++ padTail 38)))).length = 32 := by
      simp [TxscriptHash.S256.digestBytes, crypto.sha1.bytes32]
    have hml36 : 36 ≤ ms.length := by
      have := congrArg List.length Hms
      rw [hdl, List.length_take, List.length_drop] at this
      omega
    have hlen' : sint.Z sv.len = (ms.length : Int) := by
      have : sint.nat sv.len = ms.length := Hsl.1.symm
      rw [← this]; have := Hsl.2; word
    rw [show sint.Z (W64 4) = (4 : Int) from rfl, ite_eq_left_of_eq_true _ _
      (eq_true ⟨by norm_num, by rw [hlen']; omega, Hsw.2⟩)]
    have hsp := ownSlice_split_all (V := w8) (GF := GF) (W64 4) sv (DFrac.own 1) ms
      ⟨by decide, by rw [hlen', show sint.Z (W64 4) = (4 : Int) from rfl]; omega⟩
    icases hsp.1 $$ Hs with ⟨Hs1, Hs2⟩
    have wo := array_window (V := w8) (GF := GF) x_ptr 16 0 16 (ofU8 xj)
      (DFrac.own 1) (by omega) (by omega) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wo
    rw [show sint.Z (W64 0) = (0 : Int) from rfl]
    icases wo $$ x with ⟨Hos, How⟩
    wp_apply wp_slice_copy (V := w8) _ _ _ _ _ $$ [Hos Hs2] as %n ⟨%Hn, Hos, Hs2⟩
    · iframe
    have h4 : sint.nat (W64 4) = 4 := rfl
    have hos : List.take (List.take 16 (ofU8 xj)).length (List.drop 4 ms) ++
        List.drop (List.drop 4 ms).length (List.take 16 (ofU8 xj)) =
        List.take 16 (List.drop 4 ms) := by
      have e : (List.take 16 (ofU8 xj)).length = 16 := by simp [hXl]
      rw [e, List.drop_of_length_le (l := List.take 16 (ofU8 xj)) (by simp; omega),
        List.append_nil]
    rw [h4, hos]
    ihave Hx := How $$ %_ %(by simp; omega) Hos
    ihave Hs := hsp.2 $$ [Hs1 Hs2]
    · iframe
    ihave Hst := Hu $$ [Hs Hc]
    · iframe
    ihave Hst := emptySlice_array (GF := GF) (t.[hasher, go!"state"]) 108 (by norm_num) $$ Hst
    icases Hst with ⟨%st', Hst⟩
    have hnew : List.take 0 (ofU8 xj) ++ List.take 16 (List.drop 4 ms) ++ List.drop 16 (ofU8 xj) =
        ofU8 (step j.toNat xj) := by
      have h1 : List.take 16 (List.drop 4 ms) = List.take 16 (List.take 32 (List.drop 4 ms)) := by
        rw [List.take_take]; rfl
      have hm : msg = ofU8 ((adrOf j.toNat).toBytes ++ xj) := by
        rw [hmsg, hadr _ j.isLt]
        simp only [ofU8, List.map_append, List.map_take]
      rw [List.take_zero, List.nil_append, List.drop_of_length_le (l := ofU8 xj) (by omega),
        List.append_nil, h1,
        Hms, ← List.append_assoc, show padTail 38 = padTail msg.length by rw [hmsgl],
        digest_padded _ _ hpre (by omega), hm,
        show ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48) ++ ofU8 ((adrOf j.toNat).toBytes ++ xj) =
          ofU8 (pkSeed ++ BtcLean.Shrincs.zeros 48 ++ ((adrOf j.toNat).toBytes ++ xj)) by
            simp [ofU8], sha256_go]
      simp only [hstep, BtcLean.Shrincs.hashF, ofU8, List.map_take, List.append_assoc]
    rw [hnew]
    wp_for_post
    have hj1 : (j + W32 1).toNat = j.toNat + 1 := by
      rw [BitVec.toNat_add, show (W32 1 : w32).toNat = 1 from rfl]
      have := stop.isLt
      omega
    have hsub : (j + W32 1).toNat - start.toNat = (j.toNat - start.toNat) + 1 := by omega
    iframe
    iexists (j + W32 1), B4, st', d2, _
    rw [hsub, chainSteps_succ, show start.toNat + (j.toNat - start.toNat) = j.toNat by omega]
    iframe
    ipureintro
    refine ⟨Hd2, ⟨hB4l, ?_, ?_⟩, by omega⟩
    · rw [show List.take 18 B4 = List.take 18 (List.take 64 B4) by rw [List.take_take]; rfl,
        hB4w, List.take_append_of_le_length (by rw [hmsgl]; omega), hmsg, List.append_assoc,
        List.take_left' (by simp; omega)]
    · rw [show List.drop 38 B4 = List.drop 38 (List.take 64 B4) ++ List.drop 64 B4 by
          rw [← List.drop_append_of_le_length (by simp; omega), List.take_append_drop],
        List.take_append_of_le_length (by simp [hB4w, hmsgl, padTail_length, hp38]), hB4w,
        List.drop_left' hmsgl,
        List.take_of_length_le (by simp [padTail_length, hp38])]
  have hjs : stop.toNat ≤ j.toNat := by simpa [uint.Z] using hlt
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  have hfin : j.toNat - start.toNat = stop.toNat - start.toNat := by
    rcases Hj with ⟨h1, h2 | h2⟩
    · omega
    · subst h2; omega
  rw [hfin]
  iapply HΦ
  isplitl [w restore save midstate buf state]
  · iexists array.mk 640 bufc, st
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · iframe
    iexists m, p, d
    iframe
    ipureintro; exact ⟨rfl, Hdm⟩

end
end ShrincsGo
end Perennial
