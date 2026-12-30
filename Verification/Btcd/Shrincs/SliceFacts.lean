import Shrincs.Code

/-!
  # Index, buffer and path lemmas shared by FORS, WOTS and XMSS

  The signature-verification proofs cut signatures into slices at offsets
  computed in Go's `int` and `uint32`, collect 16-byte nodes into a buffer,
  and climb authentication paths. The lemmas here are the arithmetic and
  ownership facts those steps share. They sit below `Fors.lean` and
  `WotsPubKey.lean`, which do not import each other, so both can use one
  copy.

  Checked claims:
  - `sint_W64_nat`, `sint_nat_W64_nat`: an `int` built from a natural number
    below `2 ^ 63` has that value.
  - `subslice_ofU8`: Go's `bs[a:b]` of the bytes of `s` is the spec's
    `slice s a b`.
  - `tips_step`: writing a 16-byte node after `r` nodes in a zeroed buffer
    appends it to the nodes.
  - `merkleAuthRoot_succ`, `merkleAuthRoot_length`: one more level of an
    authentication-path climb hashes in the sibling at that level, and the
    climb keeps a node 16 bytes long.
  - `bit_u32`: Go's `(x >> k) & 1 == 1` on a `uint32` is the spec's
    `(x >>> k) % 2 = 1`.
  - `ownSlice_array_acc`: a slice owning a non-empty list owns the array at
    its base pointer.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8 toU8)

namespace ShrincsGo

/-- An `int` built from a natural number below `2 ^ 63` has that value. -/
theorem sint_W64_nat (k : Nat) (h : k < 2 ^ 63) : sint.Z (W64 (k : Int)) = k := by
  simp only [sint.Z, W64, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega

/-- The `int` index of a natural number below `2 ^ 63` is that number. -/
theorem sint_nat_W64_nat (k : Nat) (h : k < 2 ^ 63) : sint.nat (W64 (k : Int)) = k := by
  simp only [sint.nat, sint_W64_nat k h]; omega

/-- Go's `bs[a:b]` of the bytes of `s` is the bytes of the spec's
`slice s a b`. -/
theorem subslice_ofU8 (s : List UInt8) (a b : Nat) :
    subslice a b (ofU8 s) = ofU8 (BtcLean.Shrincs.slice s a b) := by
  simp only [subslice, ofU8, BtcLean.Shrincs.slice, List.map_drop, List.map_take]
  rw [List.drop_take]

/-- In an `n`-byte buffer that holds the `r` 16-byte nodes `P` followed by
zeros, replacing the 16 bytes at offset `16 * r` with `x`, when they fit,
gives the nodes `P ++ [x]` followed by zeros. -/
theorem tips_step (n : Nat) (P : List (List UInt8)) (hP : ∀ p ∈ P, p.length = 16)
    (x : List UInt8) (r : Nat) (hr : 16 * r + 16 ≤ n) (hPr : P.length = r) :
    (ofU8 (BtcLean.Shrincs.concat P) ++ List.replicate (n - 16 * r) (W8 0)).take (16 * r) ++
        ofU8 x ++
        (ofU8 (BtcLean.Shrincs.concat P) ++ List.replicate (n - 16 * r) (W8 0)).drop
          (16 * r + 16) =
      ofU8 (BtcLean.Shrincs.concat (P ++ [x])) ++
        List.replicate (n - 16 * (r + 1)) (W8 0) := by
  have hlen : (ofU8 (BtcLean.Shrincs.concat P)).length = 16 * r := by
    simp only [ofU8, List.length_map, BtcLean.Shrincs.concat_length_of_forall hP, hPr]
    ring
  set A := ofU8 (BtcLean.Shrincs.concat P) with hA
  have h1 : (A ++ List.replicate (n - 16 * r) (W8 0)).take (16 * r) = A := by
    rw [← hlen, List.take_left]
  have h2 : (A ++ List.replicate (n - 16 * r) (W8 0)).drop (16 * r + 16) =
      List.replicate (n - 16 * (r + 1)) (W8 0) := by
    rw [show 16 * r + 16 = A.length + 16 by omega, List.drop_append, List.drop_replicate,
      List.drop_of_length_le (by omega), List.nil_append]
    congr 1
    omega
  rw [h1, h2, hA]
  simp only [BtcLean.Shrincs.concat, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, ofU8, List.map_append]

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

/-- A slice that owns a non-empty list `bs` owns the array of `bs` at its
base pointer, and gets back its slice ownership when given that array. -/
theorem ownSlice_array_acc (s : GoSlice) (bs : List w8) (dq : DFrac) (h : bs ≠ []) :
    (s ↦*{dq} bs : IProp GF) ⊢
      typedPointsto s.ptr (array.mk (sint.Z s.len) bs) dq ∗
      (typedPointsto s.ptr (array.mk (sint.Z s.len) bs) dq -∗ s ↦*{dq} bs) := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H | ⟨H, %Hc⟩)
  · exact absurd H.2 h
  · iframe
    iintro H
    iright
    iframe
    ipureintro; exact Hc

end
end ShrincsGo
end Perennial
