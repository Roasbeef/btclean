import Shrincs.Code

/-!
  # Go semantics the pinned Perennial leaves open

  Some Go operations in the SHRINCS package have no step in the pinned
  Perennial semantics, so a triple over them cannot be proved from
  `go.Semantics` alone. This module states each as a named hypothesis, so
  the proofs above it take them as explicit arguments.

  - **Slice expressions with `uint32` bounds.** Go allows slice bounds of
    any integer type and uses their values. Goose emits `sig[i*n:(i+1)*n]`
    with `uint32` bounds unconverted (it converts an array index, but not a
    slice bound), while Perennial's slice steps are stated for `int` bounds
    only. `SliceU32Semantics` says a `uint32` bound steps to the `int` of
    the same value, in the form of the semantics' own step classes.
  - **Slice-to-array conversion `node(s)`.** `SliceToNodeContract` says
    converting a 16-byte slice to `node` returns the array of its bytes.
  - **Slice-to-array conversion `[n]byte(s)`.** `SliceToBytesContract n`
    says the same for an `n`-byte slice and `[n]byte`; the WOTS key
    recovery takes it at `n = 560` and `n = 512`.
  - **Slice-to-array-pointer conversion `(*node)(s)`.** `SliceToNodePtrContract`
    says converting a slice of at least 16 bytes to `*node` returns the
    slice's base pointer, with no ownership needed, since Go only checks the
    length.

  All four are Go's documented behavior. The three conversions are stated as
  triples rather than steps. `SliceU32Semantics` is stated only for the
  unnamed shapes `[]elem` and `[n]elem`, whose underlying type is the shape
  itself, so Perennial's lifts onto them reproduce the same step.
  `SliceU32Semantics` and `SliceToNodeContract` do not follow from
  `go.Semantics`, but they are consistent with it:
  `semanticsHypotheses_consistent` (in `SemanticsConsistent.lean`) shows both
  hold in a model of `go.Semantics` built from any model of `go.Semantics`
  and the code assumptions with an idempotent underlying-type function, and
  `SemanticsGuard.lean` pins their statements. `SliceToBytesContract` and
  `SliceToNodePtrContract` have no such consistency proof yet.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo

section
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

/-- **Slice bounds of type `uint32`.** Slicing a slice type `[]elem` with
a `uint32` low bound steps to slicing with the `int` of the same value, and
likewise for a `uint32` high bound after an `int` low bound; slicing an array
type `[n]elem` through a pointer with a `uint32` low bound steps to slicing with
the `int` of the same value. Only these two unnamed type shapes are covered,
which are the shapes the snapshot slices with `uint32` bounds. A named type is
not covered, since Perennial lifts a named type's `Slice` step from its
underlying type, and a second step for the same instruction would contradict
step determinism. -/
structure SliceU32Semantics : Prop where
  /-- A `uint32` low bound on a slice type is its `int` value. -/
  low (elem : go.GoType) (p hi : val) (lo : w32) :
    ⟦Slice (go.SliceType elem), (p, #lo, hi)⟧ ⤳[under]
      (Slice (go.SliceType elem) (p, #(W64 (uint.Z lo)), hi))
  /-- A `uint32` high bound after an `int` low bound on a slice type is its
  `int` value. -/
  high (elem : go.GoType) (p : val) (lo : w64) (hi : w32) :
    ⟦Slice (go.SliceType elem), (p, #lo, #hi)⟧ ⤳[under]
      (Slice (go.SliceType elem) (p, #lo, #(W64 (uint.Z hi))))
  /-- A `uint32` low bound on an array type is its `int` value. -/
  lowArray (n : Int) (elem : go.GoType) (p hi : val) (lo : w32) :
    ⟦Slice (go.ArrayType n elem), (p, #lo, hi)⟧ ⤳[under]
      (Slice (go.ArrayType n elem) (p, #(W64 (uint.Z lo)), hi))

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Go's slice-to-array conversion `node(s)`.** Converting a byte slice of
exactly 16 elements `bs` to `node` returns the 16-byte array of `bs` and
leaves the slice as it was. -/
def SliceToNodeContract : Prop :=
  ∀ (s : GoSlice) (bs : List w8) (dq : DFrac), bs.length = 16 →
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte) node.ty))) (Val #s))
    {{ RET #(array.mk 16 bs : GoArray w8 16); s ↦*{dq} bs }}

/-- **Go's slice-to-array conversion `[n]byte(s)`.** Converting a byte slice
of exactly `n` elements `bs` to `[n]byte` returns the `n`-byte array of `bs`
and leaves the slice as it was. -/
def SliceToBytesContract (n : Nat) : Prop :=
  ∀ (s : GoSlice) (bs : List w8) (dq : DFrac), bs.length = n →
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte)
        (go.GoType.ArrayType n go.byte)))) (Val #s))
    {{ RET #(array.mk n bs : GoArray w8 n); s ↦*{dq} bs }}

/-- **Go's slice-to-array-pointer conversion `(*node)(s)`.** Converting a byte
slice of at least 16 elements to `*node` returns the slice's pointer, Go's rule
when the slice is long enough. -/
def SliceToNodePtrContract : Prop :=
  ∀ (s : GoSlice), 16 ≤ sint.Z s.len →
    {{ (True : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte)
        (go.GoType.PointerType node.ty)))) (Val #s))
    {{ RET #s.ptr; True }}

end
end ShrincsGo
end Perennial
