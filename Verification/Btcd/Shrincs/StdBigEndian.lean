import Shrincs.Std
import Txscript.Crypto.Hash.Sha256
import BtcLean.Crypto.Shrincs.Scheme

/-!
  # `binary.BigEndian`, from the standard library's bodies

  The SHRINCS code writes and reads big-endian integers through the package
  variable `binary.BigEndian`: `PutUint16`/`PutUint32`/`PutUint64` to build
  addresses and hash inputs, `Uint16`/`Uint64` to read the leaf index
  from a message digest, and `Uint32` to read the chaining words of the
  midstate. The pointer method loads the variable and calls the
  value method, whose body is Perennial's translation of `encoding/binary`,
  reached through the `MethodUnfold` instances of
  `bigEndian.TypeAssumptions`. The proofs follow
  `Txscript/Tokenizer/StdLittleEndian.lean`, with the byte order reversed and
  the results stated with the spec's `toBytesBE` and `fromBytesBE`.

  `bigEndian` is a struct with no fields, so its points-to is the address
  being non-null (`bigEndian_global`), as for `littleEndian` in
  `Txscript/Init/LittleEndian.lean`. Perennial's own `TypedPointsto` instance
  lives in `GeneratedProof/encoding/binary`, which is not built here, so this
  file restates it in `proofgen`'s form.

  Checked claims:
  * `be8`, `be16`, `be32`, `be64`: the big-endian bytes of a Go word are the
    shifted-and-truncated bytes the Go body stores.
  * `beToU16_2`, `beToU32_4`, `beToU64_8`: the big-endian value of two
    (four, eight) bytes is the shift-and-or expression the Go body computes.
  * `bigEndian_global`: a non-null address gives the variable's points-to.
  * `wpPutUint16`, `wpPutUint32`, `wpPutUint64`: each overwrites the first
    bytes of a slice with `toBytesBE` of the value.
  * `wpUint16`, `wpUint32`, `wpUint64`: each returns `fromBytesBE` of the
    slice's first bytes.
  * `wpPutUint16At`, `wpPutUint32At`, `wpPutUint64At`: the same writes on a
    window `a[lo:hi]` of a byte array, stated on the array.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open BtcLean.Shrincs (toBytesBE fromBytesBE)

namespace ShrincsGo

/-- The one-byte big-endian encoding of a byte `v` is `[v]`. -/
theorem be8 (v : w8) : ofU8 (toBytesBE 1 v.toNat) = [v] := by
  simp [ofU8, toBytesBE]

/-- The `k`-byte big-endian encoding of any number has `k` bytes. -/
theorem ofU8_toBytesBE_length (k x : Nat) : (ofU8 (toBytesBE k x)).length = k := by
  simp [ofU8]

/-- The two big-endian bytes of a 16-bit word `v` are `v >> 8` and `v`,
each truncated to a byte. -/
theorem be16 (v : w16) : ofU8 (toBytesBE 2 v.toNat) =
    [W8 (uint.Z (v >>> W64 8)), W8 (uint.Z v)] := by
  simp only [ofU8, toBytesBE, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    BitVec.ofInt_ofNat, BitVec.ushiftRight_eq', BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    BitVec.ofInt_natCast, BitVec.toNat_ushiftRight, BitVec.ofNat_toNat, List.cons.injEq,
    _root_.and_true]
  refine ⟨?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow])

/-- The four big-endian bytes of a 32-bit word `v` are `v >> 24`, `v >> 16`,
`v >> 8` and `v`, each truncated to a byte. -/
theorem be32 (v : w32) : ofU8 (toBytesBE 4 v.toNat) =
    [W8 (uint.Z (v >>> W64 24)), W8 (uint.Z (v >>> W64 16)), W8 (uint.Z (v >>> W64 8)),
      W8 (uint.Z v)] := by
  simp only [ofU8, toBytesBE, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    BitVec.ofInt_ofNat, BitVec.ushiftRight_eq', BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    BitVec.ofInt_natCast, BitVec.toNat_ushiftRight, BitVec.ofNat_toNat, List.cons.injEq,
    _root_.and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul])

/-- The eight big-endian bytes of a 64-bit word `v` are `v >> 56` down to
`v`, each truncated to a byte. -/
theorem be64 (v : w64) : ofU8 (toBytesBE 8 v.toNat) =
    [W8 (uint.Z (v >>> W64 56)), W8 (uint.Z (v >>> W64 48)), W8 (uint.Z (v >>> W64 40)),
      W8 (uint.Z (v >>> W64 32)), W8 (uint.Z (v >>> W64 24)), W8 (uint.Z (v >>> W64 16)),
      W8 (uint.Z (v >>> W64 8)), W8 (uint.Z v)] := by
  simp only [ofU8, toBytesBE, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    BitVec.ofInt_ofNat, BitVec.ushiftRight_eq', BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    BitVec.ofInt_natCast, BitVec.toNat_ushiftRight, BitVec.ofNat_toNat, List.cons.injEq,
    _root_.and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul])

/-- The 16-bit big-endian value of `[w0, w1]` is `w1 ||| (w0 <<< 8)`. -/
theorem beToU16_2 (w0 w1 : w8) :
    BitVec.ofNat 16 (fromBytesBE (toU8 [w0, w1])) = W16 (uint.Z w1) ||| W16 (uint.Z
        w0) <<< W64 8 := by
  simp only [W16, W64, uint.Z, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.shiftLeft_eq', BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int,
    Int.reduceMod, Int.reduceToNat]
  apply BitVec.eq_of_toNat_eq
  have := w0.isLt; have := w1.isLt
  have h0 : (w1.setWidth 16).toNat = w1.toNat := by simp; omega
  rw [TxscriptHash.toNat_or_shl _ w0 8 (by omega) (by omega), BitVec.toNat_ofNat]
  simp [fromBytesBE, toU8]
  omega

/-- The 32-bit big-endian value of `[w0, w1, w2, w3]` is
`w3 ||| (w2 <<< 8) ||| (w1 <<< 16) ||| (w0 <<< 24)`. -/
theorem beToU32_4 (w0 w1 w2 w3 : w8) :
    BitVec.ofNat 32 (fromBytesBE (toU8 [w0, w1, w2, w3])) =
      W32 (uint.Z w3) ||| W32 (uint.Z w2) <<< W64 8 ||| W32 (uint.Z w1) <<< W64 16 |||
        W32 (uint.Z w0) <<< W64 24 := by
  simp only [W32, W64, uint.Z, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.shiftLeft_eq', BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int,
    Int.reduceMod, Int.reduceToNat]
  apply BitVec.eq_of_toNat_eq
  have := w0.isLt; have := w1.isLt; have := w2.isLt; have := w3.isLt
  have h0 : (w3.setWidth 32).toNat = w3.toNat := by simp; omega
  have h1 := TxscriptHash.toNat_or_shl (w3.setWidth 32) w2 8 (by omega) (by omega)
  have h2 := TxscriptHash.toNat_or_shl (w3.setWidth 32 ||| w2.setWidth 32 <<< 8) w1 16
    (by omega) (by omega)
  rw [TxscriptHash.toNat_or_shl _ w0 24 (by omega) (by omega), BitVec.toNat_ofNat]
  simp only [fromBytesBE, toU8, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    UInt8.toNat_ofBitVec]
  omega

/-- The 64-bit big-endian value of `[w0, ..., w7]` is
`w7 ||| (w6 <<< 8) ||| ... ||| (w0 <<< 56)`. -/
theorem beToU64_8 (w0 w1 w2 w3 w4 w5 w6 w7 : w8) :
    BitVec.ofNat 64 (fromBytesBE (toU8 [w0, w1, w2, w3, w4, w5, w6, w7])) =
      W64 (uint.Z w7) ||| W64 (uint.Z w6) <<< W64 8 ||| W64 (uint.Z w5) <<< W64 16 |||
        W64 (uint.Z w4) <<< W64 24 ||| W64 (uint.Z w3) <<< W64 32 ||| W64 (uint.Z w2) <<< W64 40 |||
        W64 (uint.Z w1) <<< W64 48 ||| W64 (uint.Z w0) <<< W64 56 := by
  simp only [W64, uint.Z, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.shiftLeft_eq', BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int,
    Int.reduceMod, Int.reduceToNat]
  apply BitVec.eq_of_toNat_eq
  have := w0.isLt; have := w1.isLt; have := w2.isLt; have := w3.isLt
  have := w4.isLt; have := w5.isLt; have := w6.isLt; have := w7.isLt
  have h0 : (w7.setWidth 64).toNat = w7.toNat := by simp; omega
  have h1 := TxscriptHash.toNat_or_shl (w7.setWidth 64) w6 8 (by omega) (by omega)
  have h2 := TxscriptHash.toNat_or_shl (w7.setWidth 64 ||| w6.setWidth 64 <<< 8) w5 16 (by
      omega) (by omega)
  have h3 := TxscriptHash.toNat_or_shl (w7.setWidth 64 ||| w6.setWidth 64 <<< 8 ||| w5.setWidth 64
      <<< 16) w4 24
    (by omega) (by omega)
  have h4 := TxscriptHash.toNat_or_shl (w7.setWidth 64 ||| w6.setWidth 64 <<< 8 ||| w5.setWidth 64
      <<< 16 |||
    w4.setWidth 64 <<< 24) w3 32 (by omega) (by omega)
  have h5 := TxscriptHash.toNat_or_shl (w7.setWidth 64 ||| w6.setWidth 64 <<< 8 ||| w5.setWidth 64
      <<< 16 |||
    w4.setWidth 64 <<< 24 ||| w3.setWidth 64 <<< 32) w2 40 (by omega) (by omega)
  have h6 := TxscriptHash.toNat_or_shl (w7.setWidth 64 ||| w6.setWidth 64 <<< 8 ||| w5.setWidth 64
      <<< 16 |||
    w4.setWidth 64 <<< 24 ||| w3.setWidth 64 <<< 32 ||| w2.setWidth 64 <<< 40) w1 48
    (by omega) (by omega)
  rw [TxscriptHash.toNat_or_shl _ w0 56 (by omega) (by omega), BitVec.toNat_ofNat]
  simp only [fromBytesBE, toU8, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    UInt8.toNat_ofBitVec]
  omega

/-- Discharge the bounds check of a constant `IndexRef`. -/
local macro "idx_if" : tactic =>
  `(tactic| (rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
      simp (disch := decide) only [TxscriptHash.sint_W64_lit]
      simp only [sint.nat, sint.Z, List.length_append, List.length_cons, List.length_nil] at *
      omega⟩)]))

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [encoding.binary.bigEndian.TypeAssumptions]

/-- Points-to of a `bigEndian`: one points-to per field, of which there are
none (Goose `proofgen`). -/
noncomputable instance bigEndian_typed_pointsto :
    TypedPointsto (GF := GF) encoding.binary.bigEndian where
  typedPointstoDef l v dq := iprop(
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

/-- A `bigEndian` value is typed by its underlying struct type (Goose
`proofgen`). -/
noncomputable instance bigEndian_into_val_typed :
    IntoValTypedUnderlying (GF := GF) encoding.binary.bigEndian
      encoding.binary.bigEndian.underlying := by
  solve_into_val_typed_struct

omit [GooseSemantics] [encoding.binary.bigEndian.TypeAssumptions] in
/-- If the address of the package variable `BigEndian` is non-null, the
variable holds any `bigEndian` value `be` read-only. -/
theorem bigEndian_global (be : encoding.binary.bigEndian)
    (hnn : globalAddr encoding.binary.BigEndian ≠ null) :
    ⊢ (globalAddr encoding.binary.BigEndian ↦□ be : IProp GF) := by
  rw [typedPointsto_unseal_eq]
  iintro
  isplitl
  · change iprop(emp) ⊢ iprop("_" ∷ True)
    iintro _; unfold named; itrivial
  · ipureintro; exact hnn

/-- The value method `PutUint16(b, v)` of a `bigEndian` value, on a slice of
at least 2 bytes, overwrites the first 2 with the big-endian bytes of `v`. -/
theorem wpPutUint16 (be : encoding.binary.bigEndian) (b : GoSlice) (space rem : List w8)
    (v : w16) (hlen : space.length = 2) :
    {{ (b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val #(methods encoding.binary.bigEndian.ty go!"PutUint16" #be)) (Val #b))
        (Val #v))
    {{ RET #(); b ↦* (ofU8 (toBytesBE 2 v.toNat) ++ rem) }} := by
  obtain ⟨w0, w1, rfl⟩ : ∃ w0 w1, space = [w0, w1] := by
    match space, hlen with
    | [w0, w1], _ => exact ⟨w0, w1, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  iapply HΦ
  rw [be16]
  simp only [List.cons_append, List.set_cons_succ, List.set_cons_zero, List.nil_append]
  iexact Hb

/-- The value method `PutUint32(b, v)` of a `bigEndian` value, on a slice of
at least 4 bytes, overwrites the first 4 with the big-endian bytes of `v`. -/
theorem wpPutUint32 (be : encoding.binary.bigEndian) (b : GoSlice) (space rem : List w8)
    (v : w32) (hlen : space.length = 4) :
    {{ (b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val #(methods encoding.binary.bigEndian.ty go!"PutUint32" #be)) (Val #b))
        (Val #v))
    {{ RET #(); b ↦* (ofU8 (toBytesBE 4 v.toNat) ++ rem) }} := by
  obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ w0 w1 w2 w3, space = [w0, w1, w2, w3] := by
    match space, hlen with
    | [w0, w1, w2, w3], _ => exact ⟨w0, w1, w2, w3, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ w3 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  iapply HΦ
  rw [be32]
  simp only [List.cons_append, List.set_cons_succ, List.set_cons_zero, List.nil_append]
  iexact Hb

/-- The value method `PutUint64(b, v)` of a `bigEndian` value, on a slice of
at least 8 bytes, overwrites the first 8 with the big-endian bytes of `v`. -/
theorem wpPutUint64 (be : encoding.binary.bigEndian) (b : GoSlice) (space rem : List w8)
    (v : w64) (hlen : space.length = 8) :
    {{ (b ↦* (space ++ rem) : IProp GF) }}
      (App (App (Val #(methods encoding.binary.bigEndian.ty go!"PutUint64" #be)) (Val #b))
        (Val #v))
    {{ RET #(); b ↦* (ofU8 (toBytesBE 8 v.toNat) ++ rem) }} := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ :
      ∃ w0 w1 w2 w3 w4 w5 w6 w7, space = [w0, w1, w2,
      w3, w4, w5, w6, w7] := by
    match space, hlen with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ w7 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [TxscriptHash.sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  iapply HΦ
  rw [be64]
  simp only [List.cons_append, List.set_cons_succ, List.set_cons_zero, List.nil_append]
  iexact Hb

/-- The value method `Uint16(b)` of a `bigEndian` value, on a slice whose
first 2 bytes are `bs`, returns their big-endian value and gives the slice
back. -/
theorem wpUint16 (be : encoding.binary.bigEndian) (b : GoSlice) (bs rem : List w8)
    (dq : DFrac) (hlen : bs.length = 2) :
    {{ (b ↦*{dq} (bs ++ rem) : IProp GF) }}
      (App (Val #(methods encoding.binary.bigEndian.ty go!"Uint16" #be)) (Val #b))
    {{ RET #(BitVec.ofNat 16 (fromBytesBE (toU8 bs))); b ↦*{dq} (bs ++ rem) }} := by
  obtain ⟨w0, w1, rfl⟩ : ∃ w0 w1, bs = [w0, w1] := by
    match bs, hlen with
    | [w0, w1], _ => exact ⟨w0, w1, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w0 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  rw [beToU16_2]
  iapply HΦ $$ Hb

/-- The value method `Uint32(b)` of a `bigEndian` value, on a slice whose
first 4 bytes are `bs`, returns their big-endian value and gives the slice
back. -/
theorem wpUint32 (be : encoding.binary.bigEndian) (b : GoSlice) (bs rem : List w8)
    (dq : DFrac) (hlen : bs.length = 4) :
    {{ (b ↦*{dq} (bs ++ rem) : IProp GF) }}
      (App (Val #(methods encoding.binary.bigEndian.ty go!"Uint32" #be)) (Val #b))
    {{ RET #(BitVec.ofNat 32 (fromBytesBE (toU8 bs))); b ↦*{dq} (bs ++ rem) }} := by
  obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ w0 w1 w2 w3, bs = [w0, w1, w2, w3] := by
    match bs, hlen with
    | [w0, w1, w2, w3], _ => exact ⟨w0, w1, w2, w3, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w3 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w3 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w2 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w0 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  rw [beToU32_4]
  iapply HΦ $$ Hb

/-- The value method `Uint64(b)` of a `bigEndian` value, on a slice whose
first 8 bytes are `bs`, returns their big-endian value and gives the slice
back. -/
theorem wpUint64 (be : encoding.binary.bigEndian) (b : GoSlice) (bs rem : List w8)
    (dq : DFrac) (hlen : bs.length = 8) :
    {{ (b ↦*{dq} (bs ++ rem) : IProp GF) }}
      (App (Val #(methods encoding.binary.bigEndian.ty go!"Uint64" #be)) (Val #b))
    {{ RET #(BitVec.ofNat 64 (fromBytesBE (toU8 bs))); b ↦*{dq} (bs ++ rem) }} := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ :
      ∃ w0 w1 w2 w3 w4 w5 w6 w7, bs = [w0, w1, w2, w3,
      w4, w5, w6, w7] := by
    match bs, hlen with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w7 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w7 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w6 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w5 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w4 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w3 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w2 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w0 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  rw [beToU64_8]
  iapply HΦ $$ Hb


/-- `PutUint16` of a `bigEndian` value on the window `a[lo:lo+2]` of a byte
array `a` overwrites those 2 bytes of the array with the big-endian bytes of
`v`. -/
theorem wpPutUint16At (be : encoding.binary.bigEndian) (l : Loc) (n lo : Nat) (vs : List w8)
    (v : w16) (hhi : lo + 2 ≤ n) (hn : n < 2 ^ 63) :
    {{ (typedPointsto l (array.mk (n : Int) vs) (DFrac.own 1) : IProp GF) }}
      (App (App (Val #(methods encoding.binary.bigEndian.ty go!"PutUint16" #be))
        (Val #(slice.mk (arrayIndexRef w8 (lo : Int) l) (W64 ((lo + 2 : Nat) : Int) - W64 (lo :
            Int))
          (W64 (n : Int) - W64 (lo : Int))))) (Val #v))
    {{ RET #(); typedPointsto l
        (array.mk (n : Int) (vs.take lo ++ ofU8 (toBytesBE 2 v.toNat) ++ vs.drop (lo + 2)))
        (DFrac.own 1) }} := by
  iintro %Φ Ha HΦ
  icases array_len _ _ _ _ $$ Ha with %Hlen
  icases array_window l n lo (lo + 2) vs _ (by omega) hhi hn $$ Ha with ⟨Hs, Hw⟩
  simp only [Nat.add_sub_cancel_left]
  wp_apply wpPutUint16 be _ ((vs.drop lo).take 2) [] v (by simp; omega) $$ [Hs] with Hs
  · rw [List.append_nil]; iexact Hs
  iapply HΦ
  rw [List.append_nil]
  ispecialize Hw $$ %(ofU8 (toBytesBE 2 v.toNat))
  iapply Hw $$ %(by simp [ofU8, toBytesBE]) Hs

/-- `PutUint32` of a `bigEndian` value on the window `a[lo:lo+4]` of a byte
array `a` overwrites those 4 bytes of the array with the big-endian bytes of
`v`. -/
theorem wpPutUint32At (be : encoding.binary.bigEndian) (l : Loc) (n lo : Nat) (vs : List w8)
    (v : w32) (hhi : lo + 4 ≤ n) (hn : n < 2 ^ 63) :
    {{ (typedPointsto l (array.mk (n : Int) vs) (DFrac.own 1) : IProp GF) }}
      (App (App (Val #(methods encoding.binary.bigEndian.ty go!"PutUint32" #be))
        (Val #(slice.mk (arrayIndexRef w8 (lo : Int) l) (W64 ((lo + 4 : Nat) : Int) - W64 (lo :
            Int))
          (W64 (n : Int) - W64 (lo : Int))))) (Val #v))
    {{ RET #(); typedPointsto l
        (array.mk (n : Int) (vs.take lo ++ ofU8 (toBytesBE 4 v.toNat) ++ vs.drop (lo + 4)))
        (DFrac.own 1) }} := by
  iintro %Φ Ha HΦ
  icases array_len _ _ _ _ $$ Ha with %Hlen
  icases array_window l n lo (lo + 4) vs _ (by omega) hhi hn $$ Ha with ⟨Hs, Hw⟩
  simp only [Nat.add_sub_cancel_left]
  wp_apply wpPutUint32 be _ ((vs.drop lo).take 4) [] v (by simp; omega) $$ [Hs] with Hs
  · rw [List.append_nil]; iexact Hs
  iapply HΦ
  rw [List.append_nil]
  ispecialize Hw $$ %(ofU8 (toBytesBE 4 v.toNat))
  iapply Hw $$ %(by simp [ofU8, toBytesBE]) Hs

/-- `PutUint64` of a `bigEndian` value on the window `a[lo:lo+8]` of a byte
array `a` overwrites those 8 bytes of the array with the big-endian bytes of
`v`. -/
theorem wpPutUint64At (be : encoding.binary.bigEndian) (l : Loc) (n lo : Nat) (vs : List w8)
    (v : w64) (hhi : lo + 8 ≤ n) (hn : n < 2 ^ 63) :
    {{ (typedPointsto l (array.mk (n : Int) vs) (DFrac.own 1) : IProp GF) }}
      (App (App (Val #(methods encoding.binary.bigEndian.ty go!"PutUint64" #be))
        (Val #(slice.mk (arrayIndexRef w8 (lo : Int) l) (W64 ((lo + 8 : Nat) : Int) - W64 (lo :
            Int))
          (W64 (n : Int) - W64 (lo : Int))))) (Val #v))
    {{ RET #(); typedPointsto l
        (array.mk (n : Int) (vs.take lo ++ ofU8 (toBytesBE 8 v.toNat) ++ vs.drop (lo + 8)))
        (DFrac.own 1) }} := by
  iintro %Φ Ha HΦ
  icases array_len _ _ _ _ $$ Ha with %Hlen
  icases array_window l n lo (lo + 8) vs _ (by omega) hhi hn $$ Ha with ⟨Hs, Hw⟩
  simp only [Nat.add_sub_cancel_left]
  wp_apply wpPutUint64 be _ ((vs.drop lo).take 8) [] v (by simp; omega) $$ [Hs] with Hs
  · rw [List.append_nil]; iexact Hs
  iapply HΦ
  rw [List.append_nil]
  ispecialize Hw $$ %(ofU8 (toBytesBE 8 v.toNat))
  iapply Hw $$ %(by simp [ofU8, toBytesBE]) Hs

end
end ShrincsGo
end Perennial
