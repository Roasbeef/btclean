import Shrincs.StdBigEndian
import Txscript.Crypto.Hash.Sha256MarshalGoose

/-!
  # Go's SHA-256 state marshalling, and `UnmarshalContract` proved

  The SHRINCS hasher saves the SHA-256 state after the padded `pk_seed` block
  with `MarshalBinary` and restores it before every hash with
  `UnmarshalBinary`. `Hasher.lean` takes the restore step as the hypothesis
  `UnmarshalContract marshaled`, for an abstract relation `marshaled`. This
  file proves both methods from Goose's translation of Go's
  `crypto/internal/fips140/sha256` source (`Sha256MarshalGoose.lean`) and
  discharges that hypothesis for the concrete relation `marshaledSha256`:
  `ms` is `marshalDigest d`, the 108 bytes `MarshalBinary` writes, for some
  digest `d` that has absorbed `pre`.

  The proofs rest on `Sha256MarshalCode`, which says the methods and the
  `byteorder` functions they call run their translated bodies, and on the
  Script proofs' `Sha256Code` for the `Digest` type's facts. Neither says
  what the code computes.

  `UnmarshalBinary` compares the state's magic against the receiver's
  `is224` field, so it restores a SHA-256 state only into a SHA-256
  receiver; `UnmarshalContract` carries that precondition.

  Checked claims:
  - `wpBEUint32`, `wpBEUint64`: `BEUint32`/`BEUint64` return the big-endian
    value of a slice's first bytes.
  - `wpConsumeUint32`, `wpConsumeUint64`: each returns the rest of the slice
    and the big-endian value of its first bytes.
  - `wpBEAppendUint32`, `wpBEAppendUint64`: each appends the big-endian
    bytes of a word.
  - `wpAppendBinary`, `wpMarshalBinary`: on a SHA-256 digest `d`, each writes
    `marshalDigest d`.
  - `wpUnmarshalBinary`: on the magic, eight words, 64 buffer bytes and a
    length, it returns `nil` and sets the digest's words, buffer and length
    to them and its buffered count to the length modulo 64.
  - `absorbed_restored`: the digest so restored from `marshalDigest d` has
    absorbed what `d` had.
  - `unmarshalContract_of`: `UnmarshalContract marshaledSha256`.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)
open TxscriptHash.S256Go
open crypto.internal.fips140.sha256
open BtcLean.Shrincs (toBytesBE fromBytesBE)

namespace ShrincsGo

/-- **The code assumptions of the SHA-256 marshalling proofs**: the binary
marshalling methods of `*sha256.Digest`, the functions they call and the
`fips140deps/byteorder` functions those call are Goose's translations of their
Go bodies (`Sha256MarshalGoose.lean`). -/
structure Sha256MarshalCode [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] : Prop where
  /-- `(*Digest).MarshalBinary` unfolds to its body. -/
  marshalBinary_unfold : MethodUnfold (go.GoType.PointerType Digest.ty) go!"MarshalBinary"
    marshal.Digest.MarshalBinary.impl
  /-- `(*Digest).AppendBinary` unfolds to its body. -/
  appendBinary_unfold : MethodUnfold (go.GoType.PointerType Digest.ty) go!"AppendBinary"
    marshal.Digest.AppendBinary.impl
  /-- `(*Digest).UnmarshalBinary` unfolds to its body. -/
  unmarshalBinary_unfold : MethodUnfold (go.GoType.PointerType Digest.ty) go!"UnmarshalBinary"
    marshal.Digest.UnmarshalBinary.impl
  /-- `consumeUint32` unfolds to its body. -/
  consumeUint32_unfold : FuncUnfold consumeUint32 [] marshal.consumeUint32.impl
  /-- `consumeUint64` unfolds to its body. -/
  consumeUint64_unfold : FuncUnfold consumeUint64 [] marshal.consumeUint64.impl
  /-- `fips140deps/byteorder.BEUint32` unfolds to its body. -/
  beUint32_unfold : FuncUnfold crypto.internal.fips140deps.byteorder.BEUint32 []
    crypto.internal.fips140deps.byteorder.BEUint32.impl
  /-- `fips140deps/byteorder.BEUint64` unfolds to its body. -/
  beUint64_unfold : FuncUnfold crypto.internal.fips140deps.byteorder.BEUint64 []
    crypto.internal.fips140deps.byteorder.BEUint64.impl
  /-- `fips140deps/byteorder.BEAppendUint32` unfolds to its body. -/
  beAppendUint32_unfold : FuncUnfold crypto.internal.fips140deps.byteorder.BEAppendUint32 []
    crypto.internal.fips140deps.byteorder.BEAppendUint32.impl
  /-- `fips140deps/byteorder.BEAppendUint64` unfolds to its body. -/
  beAppendUint64_unfold : FuncUnfold crypto.internal.fips140deps.byteorder.BEAppendUint64 []
    crypto.internal.fips140deps.byteorder.BEAppendUint64.impl
  /-- `internal/byteorder`'s function bodies. -/
  internalByteorder : internal.byteorder.Assumptions

/-- Discharge the bounds check of a constant `IndexRef`. -/
local macro "idx_if" : tactic =>
  `(tactic| (rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by
      simp (disch := decide) only [TxscriptHash.sint_W64_lit]
      simp only [sint.nat, sint.Z, List.length_append, List.length_cons, List.length_nil] at *
      omega⟩)]))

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

/-- Decoding the four big-endian bytes of a 32-bit word gives the word back. -/
theorem be32_roundtrip (w : w32) :
    BitVec.ofNat 32 (fromBytesBE (toU8 (ofU8 (toBytesBE 4 w.toNat)))) = w := by
  rw [TxscriptCrypto.toU8_ofU8, BtcLean.Shrincs.fromBytesBE_toBytesBE,
    Nat.mod_eq_of_lt (by have := w.isLt; norm_num at *; omega)]
  simp

/-- Decoding the eight big-endian bytes of a 64-bit word gives the word back. -/
theorem be64_roundtrip (w : w64) :
    BitVec.ofNat 64 (fromBytesBE (toU8 (ofU8 (toBytesBE 8 w.toNat)))) = w := by
  rw [TxscriptCrypto.toU8_ofU8, BtcLean.Shrincs.fromBytesBE_toBytesBE,
    Nat.mod_eq_of_lt (by have := w.isLt; norm_num at *; omega)]
  simp

/-- The magic `"sha\x03"` that starts a marshaled SHA-256 state. -/
def magic256Bytes : List w8 := [W8 115, W8 104, W8 97, W8 3]

/-- **The state `MarshalBinary` writes for a SHA-256 digest `d`**: the magic,
the eight chaining words big-endian, the buffered bytes `x[:nx]` padded with
zeros to 64 bytes, and the length big-endian, 108 bytes in all. -/
def marshalDigest [GooseExts] (d : Digest) : List w8 :=
  magic256Bytes ++ d.h'.arr.flatMap (fun w => ofU8 (toBytesBE 4 w.toNat)) ++
    d.x'.arr.take (sint.nat d.nx') ++ List.replicate (64 - sint.nat d.nx') (W8 0) ++
    ofU8 (toBytesBE 8 d.len'.toNat)

/-- **`ms` is the marshaled state of a SHA-256 digest that has absorbed `pre`**:
`ms` is `marshalDigest d` for some digest `d` that has absorbed `pre`. This is
the relation `UnmarshalContract` takes. -/
def marshaledSha256 [GooseExts] (pre ms : List w8) : Prop :=
  ∃ d : Digest, absorbed d pre ∧ ms = marshalDigest d

/-- For a SHA-256 digest `d` that has absorbed `pre`, with `nx` its buffered
count: the digest has eight words, the first `nx` buffer bytes number `nx`,
`nx` is at most 64, and the digest with the same words and length, the buffer
`x[:nx]` padded with zeros and the buffered count `len % 64` has also absorbed
`pre`. -/
theorem absorbed_restored [GooseExts] (d : Digest) (pre : List w8) (hd : absorbed d pre) :
    d.h'.arr.length = 8 ∧ (d.x'.arr.take (sint.nat d.nx')).length = sint.nat d.nx' ∧
      sint.nat d.nx' ≤ 64 ∧
      absorbed (Digest.mk (array.mk 8 d.h'.arr)
        (array.mk 64 (d.x'.arr.take (sint.nat d.nx') ++
          List.replicate (64 - sint.nat d.nx') (W8 0)))
        (W64 ((d.len'.toNat % 64 : Nat) : Int)) d.len' false) pre := by
  obtain ⟨⟨hh, hnx, hx⟩, hlen, -⟩ := hd
  have hn : sint.nat d.nx' = pre.length % 64 := by
    simp only [sint.nat, hnx]; omega
  have hdl : (pre.drop (64 * (pre.length / 64))).length = pre.length % 64 := by
    simp only [List.length_drop]; omega
  have hxt : (d.x'.arr.take (sint.nat d.nx')).length = sint.nat d.nx' := by
    rw [hn, hx, hdl]
  have hlm : d.len'.toNat % 64 = pre.length % 64 := by
    rw [hlen]; simp only [W64, BitVec.toNat_ofInt]; omega
  refine ⟨by rw [hh]; rfl, hxt, by omega, ⟨?_, ?_, ?_⟩, hlen, rfl⟩
  · simp only [hh]
  · rw [hlm]; simp only [sint.Z, W64, BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le <;> omega
  · rw [← hn, List.take_left' hxt, ← hx, hn]

/-- The four big-endian bytes of a 32-bit word, as `toBytesBE` writes them, are
SHA-1's and SHA-256's `bytes32` of the word. -/
theorem toBytesBE4_eq_bytes32 (w : w32) :
    ofU8 (toBytesBE 4 w.toNat) = crypto.sha1.bytes32 w := by
  rw [be32]
  simp only [crypto.sha1.bytes32, W8, uint.Z, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;> omega

/-- The chaining words of `marshalDigest d`, for a digest whose words are
`stArr s`: the 32 bytes after the magic are the digest bytes of `s`. -/
theorem marshalDigest_words [GooseExts] (d : Digest) (s : TxscriptHash.S256.St)
    (hh : d.h' = TxscriptHash.S256.stArr s) :
    ((marshalDigest d).drop 4).take 32 = TxscriptHash.S256.digestBytes s := by
  obtain ⟨a, b, c, dd, e, f, g, h⟩ := s
  simp only [marshalDigest, magic256Bytes, hh, TxscriptHash.S256.stArr, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, toBytesBE4_eq_bytes32, TxscriptHash.S256.digestBytes]
  simp [List.append_assoc, crypto.sha1.bytes32]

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

/-- **`(*sha256.Digest).AppendBinary` serializes the chaining words.** For a
SHA-256 digest that has absorbed a whole number of blocks `m`, appending its
state to a slice `b` holding `vs` returns a slice holding `vs` and then bytes
whose 32 bytes after the 4-byte magic are the digest bytes of the chaining
words that compress `m`, with a `nil` error, and leaves the digest as it was.
The new slice and its capacity can be traded back for `b` and its capacity.
-/
def AppendContract : Prop :=
  ∀ (p : Loc) (v : Digest) (m : List w8) (b : GoSlice) (vs : List w8),
    absorbed v m → m.length % 64 = 0 →
    {{ (p ↦ v ∗ b ↦* vs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Digest.ty @!! go!"AppendBinary")) (Val #b))
    {{ (s : GoSlice), RET (PairV #s #interface.nil); ∃ ms : List w8, p ↦ v ∗
        s ↦* (vs ++ ms) ∗ ownSliceCap w8 s (DFrac.own 1) ∗
        ⌜(ms.drop 4).take 32 =
          TxscriptHash.S256.digestBytes (TxscriptHash.S256.compressAll TxscriptHash.S256.init m)⌝ ∗
        (s ↦* (vs ++ ms) ∗ ownSliceCap w8 s (DFrac.own 1) -∗
          b ↦* vs ∗ ownSliceCap w8 b (DFrac.own 1)) }}


/-- `BEUint32(b)` for a slice whose first four bytes are `bs` returns their
big-endian value and gives the slice back. -/
theorem wpBEUint32 (M : Sha256MarshalCode) (b : GoSlice) (bs rem : List w8) (dq : DFrac)
    (hlen : bs.length = 4) :
    {{ (b ↦*{dq} (bs ++ rem) : IProp GF) }}
      (App (Val (@! crypto.internal.fips140deps.byteorder.BEUint32)) (Val #b))
    {{ RET #(BitVec.ofNat 32 (fromBytesBE (toU8 bs))); b ↦*{dq} (bs ++ rem) }} := by
  have := M.beUint32_unfold; have := M.internalByteorder
  obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ w0 w1 w2 w3, bs = [w0, w1, w2, w3] := by
    match bs, hlen with
    | [w0, w1, w2, w3], _ => exact ⟨w0, w1, w2, w3, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_func_call
  wp_call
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
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w0 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  rw [beToU32_4]
  iapply HΦ $$ Hb

/-- `BEUint64(b)` for a slice whose first eight bytes are `bs` returns their
big-endian value and gives the slice back. -/
theorem wpBEUint64 (M : Sha256MarshalCode) (b : GoSlice) (bs rem : List w8) (dq : DFrac)
    (hlen : bs.length = 8) :
    {{ (b ↦*{dq} (bs ++ rem) : IProp GF) }}
      (App (Val (@! crypto.internal.fips140deps.byteorder.BEUint64)) (Val #b))
    {{ RET #(BitVec.ofNat 64 (fromBytesBE (toU8 bs))); b ↦*{dq} (bs ++ rem) }} := by
  have := M.beUint64_unfold; have := M.internalByteorder
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ :
      ∃ w0 w1 w2 w3 w4 w5 w6 w7, bs = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    match bs, hlen with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_func_call
  wp_call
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
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ dq w0 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  rw [beToU64_8]
  iapply HΦ $$ Hb

/-- `consumeUint32(b)` for a slice holding `bs ++ rem`, with `bs` four bytes,
returns the rest `b[4:]` and the big-endian value of `bs`; the rest holds
`rem`, and giving it back gives back `b`. -/
theorem wpConsumeUint32 (M : Sha256MarshalCode) (b : GoSlice) (bs rem : List w8) (dq : DFrac)
    (hlen : bs.length = 4) :
    {{ (b ↦*{dq} (bs ++ rem) : IProp GF) }}
      (App (Val (@! consumeUint32)) (Val #b))
    {{ (b' : GoSlice), RET (PairV #b' #(BitVec.ofNat 32 (fromBytesBE (toU8 bs))));
        b' ↦*{dq} rem ∗ (b' ↦*{dq} rem -∗ b ↦*{dq} (bs ++ rem)) }} := by
  have := M.consumeUint32_unfold
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  have h4 : sint.Z (W64 4) ≤ sint.Z b.len := by
    have h1 := Hlen.1
    rw [List.length_append, hlen] at h1
    have : sint.nat b.len = (sint.Z b.len).toNat := rfl
    rw [show sint.Z (W64 4) = 4 from rfl]; omega
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, h4, Hwf.2⟩)]
  wp_auto
  wp_apply wpBEUint32 M b bs rem dq hlen $$ [Hb] as Hb
  · iframe
  have hsplit := ownSlice_split_all (V := w8) (GF := GF) (W64 4) b dq (bs ++ rem)
    ⟨by decide, h4⟩
  have ht : (bs ++ rem).take (sint.nat (W64 4)) = bs := by
    rw [show sint.nat (W64 4) = bs.length by rw [hlen]; rfl, List.take_left]
  have hd : (bs ++ rem).drop (sint.nat (W64 4)) = rem := by
    rw [show sint.nat (W64 4) = bs.length by rw [hlen]; rfl, List.drop_left]
  rw [ht, hd] at hsplit
  icases hsplit.1 $$ Hb with ⟨H1, H2⟩
  iapply HΦ
  iframe H2
  iintro H2
  iapply hsplit.2
  iframe

/-- `consumeUint64(b)` for a slice holding `bs ++ rem`, with `bs` eight bytes,
returns the rest `b[8:]` and the big-endian value of `bs`; the rest holds
`rem`, and giving it back gives back `b`. -/
theorem wpConsumeUint64 (M : Sha256MarshalCode) (b : GoSlice) (bs rem : List w8) (dq : DFrac)
    (hlen : bs.length = 8) :
    {{ (b ↦*{dq} (bs ++ rem) : IProp GF) }}
      (App (Val (@! consumeUint64)) (Val #b))
    {{ (b' : GoSlice), RET (PairV #b' #(BitVec.ofNat 64 (fromBytesBE (toU8 bs))));
        b' ↦*{dq} rem ∗ (b' ↦*{dq} rem -∗ b ↦*{dq} (bs ++ rem)) }} := by
  have := M.consumeUint64_unfold
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  have h8 : sint.Z (W64 8) ≤ sint.Z b.len := by
    have h1 := Hlen.1
    rw [List.length_append, hlen] at h1
    have : sint.nat b.len = (sint.Z b.len).toNat := rfl
    rw [show sint.Z (W64 8) = 8 from rfl]; omega
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, h8, Hwf.2⟩)]
  wp_auto
  wp_apply wpBEUint64 M b bs rem dq hlen $$ [Hb] as Hb
  · iframe
  have hsplit := ownSlice_split_all (V := w8) (GF := GF) (W64 8) b dq (bs ++ rem)
    ⟨by decide, h8⟩
  have ht : (bs ++ rem).take (sint.nat (W64 8)) = bs := by
    rw [show sint.nat (W64 8) = bs.length by rw [hlen]; rfl, List.take_left]
  have hd : (bs ++ rem).drop (sint.nat (W64 8)) = rem := by
    rw [show sint.nat (W64 8) = bs.length by rw [hlen]; rfl, List.drop_left]
  rw [ht, hd] at hsplit
  icases hsplit.1 $$ Hb with ⟨H1, H2⟩
  iapply HΦ
  iframe H2
  iintro H2
  iapply hsplit.2
  iframe

omit [GooseExts] [GooseSemantics] [GooseInterp] in
/-- A slice length that is non-negative and whose natural value is `k` is `k`
as an integer. -/
theorem sintZ_eq_of_len {n : w64} {k : Nat} (h : k = sint.nat n ∧ 0 ≤ sint.Z n) :
    sint.Z n = k := by
  obtain ⟨rfl, h⟩ := h
  exact (Int.toNat_of_nonneg h).symm

omit [GooseSemantics] in
/-- One in-place append in a chain of appends into `b`'s array: if, whenever
`fits` holds, the slice so far is `b[0:L]` and there is room for `m` more
elements, and the append returns `bk[0:len(bk)+n]` when it fits, with `n`
being `m`, then whenever `fits` holds the result is `b[0:L+m]`. -/
theorem slice_at_step {b bk bk1 : GoSlice} {L m : Nat} {n : w64} {fits : Prop}
    (hk : fits → bk = slice.slice b w8 (W64 0) (W64 L))
    (hn : sint.Z n = m)
    (hroom : fits → (L + m : Int) ≤ sint.Z b.cap)
    (hstep : sint.Z bk.len + sint.Z n ≤ sint.Z bk.cap →
      bk1 = slice.slice bk w8 (W64 0) (bk.len + n)) :
    fits → bk1 = slice.slice b w8 (W64 0) (W64 (L + m)) := by
  intro hf
  have hr := hroom hf
  have hc : sint.Z b.cap < 2 ^ 63 := BitVec.toInt_lt
  have hn0 : sint.Z n < 2 ^ 63 := BitVec.toInt_lt
  obtain rfl := hk hf
  have hL : sint.Z (W64 (L : Int)) = L := by
    have : (L : Int) < 2 ^ 63 := by omega
    word
  have hlen : (slice.slice b w8 (W64 0) (W64 L)).len = W64 L := by
    simp only [slice.slice]; word
  have hcap : (slice.slice b w8 (W64 0) (W64 L)).cap = b.cap := by
    simp only [slice.slice]; word
  rw [hstep (by rw [hlen, hcap, hL]; omega), hlen,
    slice_slice b (W64 0) (W64 L) (W64 0) (W64 L + n) (by decide)]
  congr 1
  word

/-- `append(sl, sl2)` as in `wp_slice_append_undo`, and when the result fits
in `sl`'s capacity, the returned slice is `sl[0:len(sl)+len(sl2)]`: the
elements land in `sl`'s own array. -/
theorem wp_slice_append_undo_at {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) w8 t]
    (sl : GoSlice) (vs : List w8) (sl2 : GoSlice) (vs' : List w8) (dq : DFrac) :
    {{ (sl ↦* vs ∗ ownSliceCap w8 sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2))
    {{ (s' : GoSlice), RET #s';
        ⌜sint.Z sl.len + sint.Z sl2.len ≤ sint.Z sl.cap →
          s' = slice.slice sl w8 (W64 0) (sl.len + sl2.len)⌝ ∗
        s' ↦* (vs ++ vs') ∗ ownSliceCap w8 s' (DFrac.own 1) ∗ sl2 ↦*{dq} vs' ∗
        (s' ↦* (vs ++ vs') ∗ ownSliceCap w8 s' (DFrac.own 1) -∗
          sl ↦* vs ∗ ownSliceCap w8 sl (DFrac.own 1)) }} := by
  wp_start_folded as ⟨Hs, Hcap, Hs2⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hlen2 := ownSlice_len _ _ _ $$ Hs2
  ihave %Hwf1 := ownSlice_wf _ _ _ $$ Hs
  by_cases hfit : sint.Z sl.len + sint.Z sl2.len ≤ sint.Z sl.cap
  · iapply wp_slice_append_fits sl sl2 _ ⟨Hlen.2, Hlen2.2⟩ hfit
    icases ownSliceCap_split (V := w8) (sl.len + sl2.len) sl $$ [Hcap] with ⟨%vs'', Hs_new, Hcap⟩
    · iframe Hcap; ipureintro; constructor <;> word
    ihave %Hlen3 := ownSlice_len _ _ _ $$ Hs_new
    wp_apply +noauto wp_slice_copy _ _ sl2 vs' dq $$ [Hs_new Hs2] with %n ⟨%Hn, Hs_new, Hs2⟩
    · iframe Hs_new Hs2
    have hd : vs''.length = vs'.length := by
      rw [Hlen3.1]; simp only [slice.slice]; word
    rw [hd, List.take_length, List.drop_of_length_le (l := vs'') (i := vs'.length) (by omega),
      List.append_nil]
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    imodintro
    iapply HΦ
    isplitr
    · ipureintro; intro _; rfl
    iframe Hs2
    isplitl [Hs Hs_new]
    · iapply ownSlice_combine sl.len sl _ vs vs' (W64 0) (sl.len + sl2.len)
        ⟨by word, by word, by word, by word⟩ $$ [Hs] Hs_new
      iapply (ownSlice_trivial_slice sl _ vs).1 $$ Hs
    isplitl [Hcap]
    · iapply ownSliceCap_slice_change_first sl sl.len (W64 0) (sl.len + sl2.len) _
        ⟨by word, by word, by word, by word, by word⟩ $$ Hcap
    · iintro ⟨Hn, Hc⟩
      iapply ownSlice_append_undo_in_place sl vs vs' (sl.len + sl2.len)
        ⟨Hlen.2, by word, by word⟩ Hlen.1
      iframe Hn Hc
  · wp_apply wp_slice_append_undo (V := w8) sl vs sl2 vs' dq $$ [Hs Hcap Hs2]
      as %s' ⟨Hs, Hc, Hs2, Hu⟩
    · iframe
    iapply HΦ
    isplitr
    · ipureintro; intro h; exact absurd h hfit
    iframe

-- `wp_slice_literal` needs the slice literal folded.
attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- `BEAppendUint32(b, v)` appends the four big-endian bytes of `v` to `b`,
and the new slice and its capacity can be traded back for the old ones. -/
theorem wpBEAppendUint32 (M : Sha256MarshalCode) (b : GoSlice) (vs : List w8) (v : w32) :
    {{ (b ↦* vs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
      (App (App (Val (@! crypto.internal.fips140deps.byteorder.BEAppendUint32)) (Val #b)) (Val #v))
    {{ (s : GoSlice), RET #s;
        ⌜sint.Z b.len + 4 ≤ sint.Z b.cap → s = slice.slice b w8 (W64 0) (b.len + W64 4)⌝ ∗
        s ↦* (vs ++ ofU8 (toBytesBE 4 v.toNat)) ∗
        ownSliceCap w8 s (DFrac.own 1) ∗
        (s ↦* (vs ++ ofU8 (toBytesBE 4 v.toNat)) ∗ ownSliceCap w8 s (DFrac.own 1) -∗
          b ↦* vs ∗ ownSliceCap w8 b (DFrac.own 1)) }} := by
  have := M.beAppendUint32_unfold; have := M.internalByteorder
  wp_start as ⟨Hb, Hc⟩
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_slice_literal [W8 (uint.Z (v >>> W64 24)), W8 (uint.Z (v >>> W64 16)),
    W8 (uint.Z (v >>> W64 8)), W8 (uint.Z v)]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hl, -⟩
  wp_auto
  wp_apply wp_slice_append_undo_at b vs _ _ (DFrac.own 1) $$ [Hb Hc Hl]
    as %s' ⟨%Hat, Hs, Hc, -, Hu⟩
  · iframe
  rw [be32]
  iapply HΦ
  isplitr
  · ipureintro
    exact Hat
  iframe

-- `wp_slice_literal` needs the slice literal folded.
attribute [-instance] go.SliceSemantics.composite_literal_slice in
/-- `BEAppendUint64(b, v)` appends the eight big-endian bytes of `v` to `b`,
and the new slice and its capacity can be traded back for the old ones. -/
theorem wpBEAppendUint64 (M : Sha256MarshalCode) (b : GoSlice) (vs : List w8) (v : w64) :
    {{ (b ↦* vs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
      (App (App (Val (@! crypto.internal.fips140deps.byteorder.BEAppendUint64)) (Val #b)) (Val #v))
    {{ (s : GoSlice), RET #s;
        ⌜sint.Z b.len + 8 ≤ sint.Z b.cap → s = slice.slice b w8 (W64 0) (b.len + W64 8)⌝ ∗
        s ↦* (vs ++ ofU8 (toBytesBE 8 v.toNat)) ∗
        ownSliceCap w8 s (DFrac.own 1) ∗
        (s ↦* (vs ++ ofU8 (toBytesBE 8 v.toNat)) ∗ ownSliceCap w8 s (DFrac.own 1) -∗
          b ↦* vs ∗ ownSliceCap w8 b (DFrac.own 1)) }} := by
  have := M.beAppendUint64_unfold; have := M.internalByteorder
  wp_start as ⟨Hb, Hc⟩
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_slice_literal [W8 (uint.Z (v >>> W64 56)), W8 (uint.Z (v >>> W64 48)),
    W8 (uint.Z (v >>> W64 40)), W8 (uint.Z (v >>> W64 32)), W8 (uint.Z (v >>> W64 24)),
    W8 (uint.Z (v >>> W64 16)), W8 (uint.Z (v >>> W64 8)), W8 (uint.Z v)]
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hl, -⟩
  wp_auto
  wp_apply wp_slice_append_undo_at b vs _ _ (DFrac.own 1) $$ [Hb Hc Hl]
    as %s' ⟨%Hat, Hs, Hc, -, Hu⟩
  · iframe
  rw [be64]
  iapply HΦ
  isplitr
  · ipureintro
    exact Hat
  iframe

/-- `d.AppendBinary(b)` for a SHA-256 digest `d` appends `marshalDigest d` to
`b`, returns the new slice and a `nil` error, and leaves the digest as it
was. When `b` has room for the 108 bytes, the new slice is `b[0:len(b)+108]`,
so the bytes land in `b`'s array. The new slice and its capacity can be
traded back for `b` and its capacity. -/
theorem wpAppendBinary (M : Sha256MarshalCode) (KS : Sha256Code) (p : Loc) (d : Digest)
    (b : GoSlice) (vs : List w8) (h224 : d.is224' = false)
    (hnx : 0 ≤ sint.Z d.nx' ∧ sint.Z d.nx' ≤ 64) :
    {{ (p ↦ d ∗ b ↦* vs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Digest.ty @!! go!"AppendBinary")) (Val #b))
    {{ (s : GoSlice), RET (PairV #s #interface.nil);
        ⌜sint.Z b.len + 108 ≤ sint.Z b.cap →
          s = slice.slice b w8 (W64 0) (W64 ((vs.length + 108 : Nat) : Int))⌝ ∗
        p ↦ d ∗ s ↦* (vs ++ marshalDigest d) ∗
        ownSliceCap w8 s (DFrac.own 1) ∗
        (s ↦* (vs ++ marshalDigest d) ∗ ownSliceCap w8 s (DFrac.own 1) -∗
          b ↦* vs ∗ ownSliceCap w8 b (DFrac.own 1)) }} := by
  have := M.appendBinary_unfold; have := KS.digest_type
  obtain ⟨⟨hl⟩, ⟨xl⟩, nxv, lenv, is224v⟩ := d
  simp only at h224 hnx
  subst h224
  iintro %Φ ⟨Hp, Hb, Hc⟩ HΦ
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hbz : sint.Z b.len = vs.length := (sintZ_eq_of_len Hbl).symm ▸ rfl
  have k0 : sint.Z b.len + 108 ≤ sint.Z b.cap →
      b = slice.slice b w8 (W64 0) (W64 ((vs.length + 0 : Nat) : Int)) := fun _ => by
    rw [Nat.add_zero, ← show b.len = W64 (vs.length : Int) by word]
    exact slice_slice_trivial b
  wp_method_call
  wp_call
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  iStructNamed Hp
  ihave %Hhl := array_len _ _ _ _ $$ h
  ihave %Hxl := array_len _ _ _ _ $$ x
  wp_auto
  wp_apply wp_string_to_bytes as %ms ⟨Hms, Hmc⟩
  ihave %Hml := ownSlice_len _ _ _ $$ Hms
  wp_apply wp_slice_append_undo_at b vs ms _ (DFrac.own 1) $$ [Hb Hc Hms]
    as %b1 ⟨%Hat, Hb, Hc, -, Hu⟩
  · iframe
  have k1 := slice_at_step k0 (m := 4) (by rw [sintZ_eq_of_len Hml]; rfl)
    (fun hf => by push_cast; omega) Hat
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ :
      ∃ h0 h1 h2 h3 h4 h5 h6 h7, hl = [h0, h1, h2, h3, h4, h5, h6, h7] := by
    match hl, Hhl with
    | [h0, h1, h2, h3, h4, h5, h6, h7], _ => exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, h4, h5, h6, h7]
    (sint.Z (W64 0)) h0
    (by decide) rfl $$ [h] as h
  · iexact h
  wp_apply wpBEAppendUint32 M _ _ h0 $$ [Hb Hc] as %b2 ⟨%Hat, Hb, Hc, Hw⟩
  · iframe
  have k2 := slice_at_step k1 (n := W64 4) (m := 4) rfl
    (fun hf => by push_cast; omega) Hat
  icases wand_trans $$ [Hw Hu] with Hu
  · iframe
  wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, h4, h5, h6, h7]
    (sint.Z (W64 1)) h1
    (by decide) rfl $$ [h] as h
  · iexact h
  wp_apply wpBEAppendUint32 M _ _ h1 $$ [Hb Hc] as %b3 ⟨%Hat, Hb, Hc, Hw⟩
  · iframe
  have k3 := slice_at_step k2 (n := W64 4) (m := 4) rfl
    (fun hf => by push_cast; omega) Hat
  icases wand_trans $$ [Hw Hu] with Hu
  · iframe
  wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, h4, h5, h6, h7]
    (sint.Z (W64 2)) h2
    (by decide) rfl $$ [h] as h
  · iexact h
  wp_apply wpBEAppendUint32 M _ _ h2 $$ [Hb Hc] as %b4 ⟨%Hat, Hb, Hc, Hw⟩
  · iframe
  have k4 := slice_at_step k3 (n := W64 4) (m := 4) rfl
    (fun hf => by push_cast; omega) Hat
  icases wand_trans $$ [Hw Hu] with Hu
  · iframe
  wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, h4, h5, h6, h7]
    (sint.Z (W64 3)) h3
    (by decide) rfl $$ [h] as h
  · iexact h
  wp_apply wpBEAppendUint32 M _ _ h3 $$ [Hb Hc] as %b5 ⟨%Hat, Hb, Hc, Hw⟩
  · iframe
  have k5 := slice_at_step k4 (n := W64 4) (m := 4) rfl
    (fun hf => by push_cast; omega) Hat
  icases wand_trans $$ [Hw Hu] with Hu
  · iframe
  wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, h4, h5, h6, h7]
    (sint.Z (W64 4)) h4
    (by decide) rfl $$ [h] as h
  · iexact h
  wp_apply wpBEAppendUint32 M _ _ h4 $$ [Hb Hc] as %b6 ⟨%Hat, Hb, Hc, Hw⟩
  · iframe
  have k6 := slice_at_step k5 (n := W64 4) (m := 4) rfl
    (fun hf => by push_cast; omega) Hat
  icases wand_trans $$ [Hw Hu] with Hu
  · iframe
  wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, h4, h5, h6, h7]
    (sint.Z (W64 5)) h5
    (by decide) rfl $$ [h] as h
  · iexact h
  wp_apply wpBEAppendUint32 M _ _ h5 $$ [Hb Hc] as %b7 ⟨%Hat, Hb, Hc, Hw⟩
  · iframe
  have k7 := slice_at_step k6 (n := W64 4) (m := 4) rfl
    (fun hf => by push_cast; omega) Hat
  icases wand_trans $$ [Hw Hu] with Hu
  · iframe
  wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, h4, h5, h6, h7]
    (sint.Z (W64 6)) h6
    (by decide) rfl $$ [h] as h
  · iexact h
  wp_apply wpBEAppendUint32 M _ _ h6 $$ [Hb Hc] as %b8 ⟨%Hat, Hb, Hc, Hw⟩
  · iframe
  have k8 := slice_at_step k7 (n := W64 4) (m := 4) rfl
    (fun hf => by push_cast; omega) Hat
  icases wand_trans $$ [Hw Hu] with Hu
  · iframe
  wp_apply crypto.sha1.wp_load_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, h4, h5, h6, h7]
    (sint.Z (W64 7)) h7
    (by decide) rfl $$ [h] as h
  · iexact h
  wp_apply wpBEAppendUint32 M _ _ h7 $$ [Hb Hc] as %b9 ⟨%Hat, Hb, Hc, Hw⟩
  · iframe
  have k9 := slice_at_step k8 (n := W64 4) (m := 4) rfl
    (fun hf => by push_cast; omega) Hat
  icases wand_trans $$ [Hw Hu] with Hu
  · iframe
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, hnx.1, hnx.2⟩)]
  have hn : W64 (((sint.Z nxv).toNat : Nat) : Int) = nxv := by word
  have wx := array_window (V := w8) (GF := GF) (p.[Digest, go!"x"]) 64 0 (sint.Z nxv).toNat xl
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero, hn] at wx
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wx $$ x with ⟨Hxs, Hxw⟩
  wp_auto
  ihave %Hxl' := ownSlice_len _ _ _ $$ Hxs
  wp_apply wp_slice_append_undo_at _ _ _ _ (DFrac.own 1) $$ [Hb Hc Hxs]
    as %b10 ⟨%Hat, Hb, Hc, Hxs, Hw⟩
  · iframe
  have k10 := slice_at_step k9 (m := (sint.Z nxv).toNat)
    (by rw [sintZ_eq_of_len Hxl']; simp; omega) (fun hf => by push_cast; omega) Hat
  icases wand_trans $$ [Hw Hu] with Hu
  · iframe
  ihave Hx := Hxw $$ %_ %(by simp; omega) Hxs
  wp_apply (wp_slice_make2 (V := w8) (st := go.byte.SliceType) (t := go.byte) (W64 64 - nxv))
    as %zs ⟨Hzs, -⟩
  · ipureintro; word
  have hz : sint.nat (W64 64 - nxv) = 64 - sint.nat nxv := by
    simp only [sint.nat]; word
  ihave %Hzl := ownSlice_len _ _ _ $$ Hzs
  wp_apply wp_slice_append_undo_at _ _ _ _ (DFrac.own 1) $$ [Hb Hc Hzs]
    as %b11 ⟨%Hat, Hb, Hc, -, Hw⟩
  · iframe
  have k11 := slice_at_step k10 (m := 64 - (sint.Z nxv).toNat)
    (by rw [sintZ_eq_of_len Hzl]; simp only [List.length_replicate, hz, sint.nat])
    (fun hf => by push_cast; omega) Hat
  icases wand_trans $$ [Hw Hu] with Hu
  · iframe
  wp_auto
  wp_apply wpBEAppendUint64 M _ _ lenv $$ [Hb Hc] as %b12 ⟨%Hat, Hb, Hc, Hw⟩
  · iframe
  have k12 := slice_at_step k11 (n := W64 8) (m := 8) rfl
    (fun hf => by push_cast; omega) Hat
  icases wand_trans $$ [Hw Hu] with Hu
  · iframe
  wp_auto
  have hx : List.take 0 xl ++ List.take (sint.Z nxv).toNat xl ++
      List.drop (sint.Z nxv).toNat xl = xl := by simp
  rw [hx]
  iapply HΦ
  isplitr
  · ipureintro
    intro hf
    rw [k12 hf]
    congr 3
    omega
  iframe
  isplitl [h Hx nx len is224]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  simp only [marshalDigest, magic256Bytes, hz, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, sint.nat]
  rw [show [W8 115, W8 104, W8 97, W8 3] = [115#8, 104#8, 97#8, 3#8] from rfl,
    show W8 0 = zero_val w8 from rfl, show BitVec.toInt nxv = sint.Z nxv from rfl]
  isplitl [Hb]
  · iframe
  iintro ⟨Hs, Hc⟩
  iapply Hu
  iframe

/-- `d.MarshalBinary()` for a SHA-256 digest `d` returns a new slice holding
`marshalDigest d` and a `nil` error, and leaves the digest as it was. -/
theorem wpMarshalBinary (M : Sha256MarshalCode) (KS : Sha256Code) (p : Loc) (d : Digest)
    (h224 : d.is224' = false) (hnx : 0 ≤ sint.Z d.nx' ∧ sint.Z d.nx' ≤ 64) :
    {{ (p ↦ d : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Digest.ty @!! go!"MarshalBinary")) (Val #()))
    {{ (s : GoSlice), RET (PairV #s #interface.nil); p ↦ d ∗ s ↦* marshalDigest d ∗
        ownSliceCap w8 s (DFrac.own 1) }} := by
  have := M.marshalBinary_unfold; have := KS.digest_type
  iintro %Φ Hp HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_slice_make3 (V := w8) (st := go.byte.SliceType) (t := go.byte) (W64 0) (W64 108)
    ⟨by decide, by decide⟩) as %b ⟨Hb, Hc, -⟩
  wp_apply wpAppendBinary M KS p d b _ h224 hnx $$ [Hp Hb Hc] as %s ⟨-, Hp, Hs, Hc, -⟩
  · iframe
  iapply HΦ
  iframe

/-- `d.UnmarshalBinary(b)` for a SHA-256 digest and a slice holding the magic,
eight words `ws` big-endian, 64 buffer bytes `xb` and a length `len`
big-endian returns `nil`, leaves the digest with words `ws`, buffer `xb`,
length `len` and buffered count `len % 64`, and gives the slice back. -/
theorem wpUnmarshalBinary (M : Sha256MarshalCode) (KS : Sha256Code) (p : Loc) (v : Digest)
    (sl : GoSlice) (dq : DFrac) (ws : List w32) (xb : List w8) (len : w64)
    (h224 : v.is224' = false) (hws : ws.length = 8) (hxb : xb.length = 64) :
    {{ (p ↦ v ∗ sl ↦*{dq} (magic256Bytes ++ ws.flatMap (fun w => ofU8 (toBytesBE 4 w.toNat)) ++
        xb ++ ofU8 (toBytesBE 8 len.toNat)) : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Digest.ty @!! go!"UnmarshalBinary")) (Val #sl))
    {{ RET #interface.nil;
        p ↦ (Digest.mk (array.mk 8 ws) (array.mk 64 xb) (W64 ((len.toNat % 64 : Nat) : Int)) len
          false) ∗
        sl ↦*{dq} (magic256Bytes ++ ws.flatMap (fun w => ofU8 (toBytesBE 4 w.toNat)) ++
          xb ++ ofU8 (toBytesBE 8 len.toNat)) }} := by
  have := M.unmarshalBinary_unfold; have := KS.digest_type
  obtain ⟨⟨hl⟩, ⟨xl⟩, nxv, lenv, is224v⟩ := v
  simp only at h224
  subst h224
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ :
      ∃ h0 h1 h2 h3 h4 h5 h6 h7, ws = [h0, h1, h2, h3, h4, h5, h6, h7] := by
    match ws, hws with
    | [h0, h1, h2, h3, h4, h5, h6, h7], _ => exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  iintro %Φ ⟨Hp, Hs⟩ HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
  wp_method_call
  wp_call
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  iStructNamed Hp
  ihave %Hhl := array_len _ _ _ _ $$ h
  ihave %Hxl := array_len _ _ _ _ $$ x
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, rfl⟩ :
      ∃ g0 g1 g2 g3 g4 g5 g6 g7, hl = [g0, g1, g2, g3, g4, g5, g6, g7] := by
    match hl, Hhl with
    | [g0, g1, g2, g3, g4, g5, g6, g7], _ => exact ⟨g0, g1, g2, g3, g4, g5, g6, g7, rfl⟩
  wp_auto
  have hms : (magic256Bytes ++ List.flatMap (fun w => ofU8 (toBytesBE 4 (BitVec.toNat w)))
      [h0, h1, h2, h3, h4, h5, h6, h7] ++ xb ++ ofU8 (toBytesBE 8 (BitVec.toNat len))).length =
      108 := by
    simp [magic256Bytes, ofU8, hxb]
  have hl108 : sint.Z sl.len = 108 := by
    have h1 := Hlen.1
    rw [hms] at h1
    have : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
    omega
  simp only [hl108, show decide ((108 : Int) < sint.Z (W64 4)) = false by decide]
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by decide, by
    rw [show sint.Z (W64 4) = 4 from rfl]; omega⟩)]
  set ms := magic256Bytes ++ List.flatMap (fun w => ofU8 (toBytesBE 4 (BitVec.toNat w)))
      [h0, h1, h2, h3, h4, h5, h6, h7] ++ xb ++ ofU8 (toBytesBE 8 (BitVec.toNat len)) with hmsd
  have hsl4 : 0 ≤ sint.Z (W64 4) ∧ sint.Z (W64 4) ≤ sint.Z sl.len := by
    rw [hl108]; decide
  have hsplit := ownSlice_split_all (V := w8) (GF := GF) (W64 4) sl dq ms hsl4
  have hmt : ms.take (sint.nat (W64 4)) = [115#8, 104#8, 97#8, 3#8] := by
    simp [hmsd, magic256Bytes]; rfl
  rw [hmt] at hsplit
  have hrest : ms.drop (sint.nat (W64 4)) = ofU8 (toBytesBE 4 h0.toNat) ++
      (ofU8 (toBytesBE 4 h1.toNat) ++ (ofU8 (toBytesBE 4 h2.toNat) ++
      (ofU8 (toBytesBE 4 h3.toNat) ++ (ofU8 (toBytesBE 4 h4.toNat) ++
      (ofU8 (toBytesBE 4 h5.toNat) ++ (ofU8 (toBytesBE 4 h6.toNat) ++
      (ofU8 (toBytesBE 4 h7.toNat) ++ (xb ++ ofU8 (toBytesBE 8 len.toNat))))))))) := by
    rw [show sint.nat (W64 4) = 4 from rfl]
    simp [hmsd, magic256Bytes]
  rw [hrest] at hsplit
  icases hsplit.1 $$ Hs with ⟨Hm, Hr⟩
  wp_apply wp_bytes_to_string (slice.slice sl w8 (W64 0) (W64 4)) [115#8, 104#8, 97#8, 3#8] dq
    $$ [Hm] as Hm
  · iframe
  have hl : sl.len = W64 108 := by word
  rw [show decide (sl.len = W64 108) = true from decide_eq_true hl]
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, hsl4.2, Hwf.2⟩)]
  wp_auto
  wp_apply wpConsumeUint32 M _ _ _ dq (ofU8_toBytesBE_length 4 _) $$ [Hr] as %B0 ⟨Hr, Hw0⟩
  · iframe
  rw [be32_roundtrip]
  wp_apply crypto.sha1.wp_store_array_elem_int (t := go.uint32) _ 8 [g0, g1, g2, g3, g4, g5, g6, g7]
    (sint.Z (W64 0)) ⟨by decide, by simp only [List.length_cons, List.length_nil]; decide⟩ h0
    $$ [h] as h
  · iexact h
  wp_apply wpConsumeUint32 M _ _ _ dq (ofU8_toBytesBE_length 4 _) $$ [Hr] as %B1 ⟨Hr, Hw1⟩
  · iframe
  rw [be32_roundtrip]
  wp_apply crypto.sha1.wp_store_array_elem_int (t := go.uint32) _ 8 [h0, g1, g2, g3, g4, g5, g6, g7]
    (sint.Z (W64 1)) ⟨by decide, by simp only [List.length_cons, List.length_nil]; decide⟩ h1
    $$ [h] as h
  · iexact h
  wp_apply wpConsumeUint32 M _ _ _ dq (ofU8_toBytesBE_length 4 _) $$ [Hr] as %B2 ⟨Hr, Hw2⟩
  · iframe
  rw [be32_roundtrip]
  wp_apply crypto.sha1.wp_store_array_elem_int (t := go.uint32) _ 8 [h0, h1, g2, g3, g4, g5, g6, g7]
    (sint.Z (W64 2)) ⟨by decide, by simp only [List.length_cons, List.length_nil]; decide⟩ h2
    $$ [h] as h
  · iexact h
  wp_apply wpConsumeUint32 M _ _ _ dq (ofU8_toBytesBE_length 4 _) $$ [Hr] as %B3 ⟨Hr, Hw3⟩
  · iframe
  rw [be32_roundtrip]
  wp_apply crypto.sha1.wp_store_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, g3, g4, g5, g6, g7]
    (sint.Z (W64 3)) ⟨by decide, by simp only [List.length_cons, List.length_nil]; decide⟩ h3
    $$ [h] as h
  · iexact h
  wp_apply wpConsumeUint32 M _ _ _ dq (ofU8_toBytesBE_length 4 _) $$ [Hr] as %B4 ⟨Hr, Hw4⟩
  · iframe
  rw [be32_roundtrip]
  wp_apply crypto.sha1.wp_store_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, g4, g5, g6, g7]
    (sint.Z (W64 4)) ⟨by decide, by simp only [List.length_cons, List.length_nil]; decide⟩ h4
    $$ [h] as h
  · iexact h
  wp_apply wpConsumeUint32 M _ _ _ dq (ofU8_toBytesBE_length 4 _) $$ [Hr] as %B5 ⟨Hr, Hw5⟩
  · iframe
  rw [be32_roundtrip]
  wp_apply crypto.sha1.wp_store_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, h4, g5, g6, g7]
    (sint.Z (W64 5)) ⟨by decide, by simp only [List.length_cons, List.length_nil]; decide⟩ h5
    $$ [h] as h
  · iexact h
  wp_apply wpConsumeUint32 M _ _ _ dq (ofU8_toBytesBE_length 4 _) $$ [Hr] as %B6 ⟨Hr, Hw6⟩
  · iframe
  rw [be32_roundtrip]
  wp_apply crypto.sha1.wp_store_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, h4, h5, g6, g7]
    (sint.Z (W64 6)) ⟨by decide, by simp only [List.length_cons, List.length_nil]; decide⟩ h6
    $$ [h] as h
  · iexact h
  wp_apply wpConsumeUint32 M _ _ _ dq (ofU8_toBytesBE_length 4 _) $$ [Hr] as %B7 ⟨Hr, Hw7⟩
  · iframe
  rw [be32_roundtrip]
  wp_apply crypto.sha1.wp_store_array_elem_int (t := go.uint32) _ 8 [h0, h1, h2, h3, h4, h5, h6, g7]
    (sint.Z (W64 7)) ⟨by decide, by simp only [List.length_cons, List.length_nil]; decide⟩ h7
    $$ [h] as h
  · iexact h
  have wx := array_window (V := w8) (GF := GF) (p.[Digest, go!"x"]) 64 0 64 xl
    (DFrac.own 1) (by omega) (by omega) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_zero, List.drop_zero] at wx
  rw [show sint.Z (W64 0) = ((0 : Nat) : Int) from rfl]
  icases wx $$ x with ⟨Hxs, Hxw⟩
  wp_apply wp_slice_copy (V := w8) _ _ _ _ dq $$ [Hxs Hr] as %n ⟨%Hn, Hxs, Hr⟩
  · iframe
  ihave %Hlb := ownSlice_len _ _ _ $$ Hr
  ihave %Hwb := ownSlice_wf _ _ _ $$ Hr
  have hxl : xl.length = 64 := by omega
  simp only [List.length_append, hxb, ofU8_toBytesBE_length, List.length_take,
    hxl] at Hlb Hwb Hn
  have hnZ : sint.Z n = 64 := by
    have : sint.nat n = (sint.Z n).toNat := rfl
    omega
  have hBZ : sint.Z B7.len = 72 := by
    have : sint.nat B7.len = (sint.Z B7.len).toNat := rfl
    omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega, Hwb.2⟩)]
  have hsp := ownSlice_split_all (V := w8) (GF := GF) n B7 dq
    (xb ++ ofU8 (toBytesBE 8 len.toNat)) ⟨by omega, by omega⟩
  have hn64 : sint.nat n = xb.length := by rw [hxb]; exact Hn.trans (by omega)
  rw [hn64, List.take_left, List.drop_left] at hsp
  icases hsp.1 $$ Hr with ⟨Hxr, Hr⟩
  wp_auto
  ihave Hr : iprop(slice.slice B7 w8 n B7.len ↦*{dq} (ofU8 (toBytesBE 8 len.toNat) ++ []))
    $$ [Hr]
  · rw [List.append_nil]; iexact Hr
  wp_apply wpConsumeUint64 M _ _ _ dq (ofU8_toBytesBE_length 8 _) $$ [Hr] as %B8 ⟨Hr, Hw8⟩
  · iframe
  rw [be64_roundtrip]
  wp_auto
  have hxs : List.take (List.take 64 xl).length (xb ++ ofU8 (toBytesBE 8 (BitVec.toNat len))) ++
      List.drop (xb ++ ofU8 (toBytesBE 8 (BitVec.toNat len))).length (List.take 64 xl) = xb := by
    simp [hxl, hxb]
  rw [hxs]
  ihave Hx := Hxw $$ %xb %hxb Hxs
  ihave Hr := Hw8 $$ Hr
  rw [List.append_nil]
  ihave HB := hsp.2 $$ [Hxr Hr]
  · iframe
  ihave HB := Hw7 $$ HB
  ihave HB := Hw6 $$ HB
  ihave HB := Hw5 $$ HB
  ihave HB := Hw4 $$ HB
  ihave HB := Hw3 $$ HB
  ihave HB := Hw2 $$ HB
  ihave HB := Hw1 $$ HB
  ihave HB := Hw0 $$ HB
  ihave Hs := hsplit.2 $$ [Hm HB]
  · iframe
  have hnx : len % W64 64 = W64 ((len.toNat % 64 : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_umod, W64, BitVec.toNat_ofInt]
    norm_num
    omega
  rw [hnx, show List.take 0 xl ++ xb ++ List.drop 64 xl = xb by simp [hxl]]
  iapply HΦ
  iframe
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- **`UnmarshalContract` holds for `marshaledSha256`**, proved from Go's
`UnmarshalBinary`: unmarshaling the state `MarshalBinary` writes for a digest
that has absorbed `pre` into any SHA-256 digest returns `nil` and leaves a
digest that has absorbed `pre`. -/
theorem unmarshalContract_of (M : Sha256MarshalCode) (KS : Sha256Code) :
    UnmarshalContract (GF := GF) marshaledSha256 := by
  intro p v pre ms sl dq h224 ⟨d, hd, hms⟩
  subst hms
  obtain ⟨hh, hxt, hn64, hd'⟩ := absorbed_restored d pre hd
  iintro %Φ ⟨Hp, Hs⟩ HΦ
  wp_apply wpUnmarshalBinary M KS p v sl dq d.h'.arr
    (d.x'.arr.take (sint.nat d.nx') ++ List.replicate (64 - sint.nat d.nx') (W8 0)) d.len'
    h224 hh (by simp [hxt]; omega) $$ [Hp Hs] as ⟨Hp, Hs⟩
  · simp only [marshalDigest, List.append_assoc]
    iframe
  iapply HΦ
  iexists _
  iframe
  isplitr
  · ipureintro; exact hd'
  simp only [marshalDigest, List.append_assoc]
  iframe


/-- **`AppendContract` holds**, proved from Go's source: `AppendBinary`
appends `marshalDigest d`, whose bytes after the magic are the chaining
words, and those are the compression of the absorbed blocks. -/
theorem appendContract_of (M : Sha256MarshalCode) (KS : Sha256Code) :
    AppendContract (GF := GF) := by
  intro p v m b vs hv hm
  obtain ⟨⟨hh, hnx, -⟩, -, h224⟩ := hv
  iintro %Φ ⟨Hp, Hb, Hc⟩ HΦ
  wp_apply wpAppendBinary M KS p v b vs h224 (by rw [hnx]; omega) $$ [Hp Hb Hc]
    as %s ⟨-, Hp, Hs, Hc, Hu⟩
  · iframe
  iapply HΦ
  iexists marshalDigest v
  iframe
  ipureintro; exact marshalDigest_words v _ hh

end
end ShrincsGo
end Perennial
