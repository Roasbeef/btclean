import Shrincs.Code

/-!
  # Go semantics the pinned Perennial leaves open

  Two Go operations in the SHRINCS package have no step in the pinned
  Perennial semantics, so a triple over them cannot be proved from
  `go.Semantics` alone. This module states each as a named hypothesis, in
  the form of the semantics' own step classes, so the proofs above it take
  them as explicit arguments.

  - **Slice expressions with `uint32` bounds.** Go allows slice bounds of
    any integer type and uses their values. Goose emits `sig[i*n:(i+1)*n]`
    with `uint32` bounds unconverted (it converts an array index, but not a
    slice bound), while Perennial's slice steps are stated for `int` bounds
    only. `SliceU32Semantics` says a `uint32` bound steps to the `int` of
    the same value.
  - **Slice-to-array conversion `node(s)`.** `SliceToNodeContract` (in
    `WotsPubKey.lean`) covers it.

  Both are Go's documented behavior. `SliceU32Semantics` is stated only for
  the unnamed shapes `[]elem` and `[n]elem`, whose underlying type is the
  shape itself, so Perennial's lifts onto them reproduce the same step. It
  does not follow from `go.Semantics`, but it is consistent with it:
  `semanticsHypotheses_consistent` (in `SemanticsConsistent.lean`) shows it
  holds in a model of `go.Semantics` built from any model of `go.Semantics`
  and the code assumptions with an idempotent underlying-type function, and
  `SemanticsGuard.lean` pins its statement.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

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
end ShrincsGo
end Perennial
