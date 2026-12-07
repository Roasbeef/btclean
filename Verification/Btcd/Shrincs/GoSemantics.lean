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

  Both hypotheses constrain only steps the semantics leaves unspecified, so
  they cannot contradict it, and both are Go's documented behavior.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace ShrincsGo

section
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

/-- **Slice bounds of type `uint32`.** Slicing with a `uint32` low bound
steps to slicing with the `int` of the same value, and likewise for a
`uint32` high bound after an `int` low bound. -/
structure SliceU32Semantics : Prop where
  /-- A `uint32` low bound is its `int` value. -/
  low (t : go.GoType) (p hi : val) (lo : w32) :
    ⟦Slice t, (p, #lo, hi)⟧ ⤳[under] (Slice t (p, #(W64 (uint.Z lo)), hi))
  /-- A `uint32` high bound after an `int` low bound is its `int` value. -/
  high (t : go.GoType) (p : val) (lo : w64) (hi : w32) :
    ⟦Slice t, (p, #lo, #hi)⟧ ⤳[under] (Slice t (p, #lo, #(W64 (uint.Z hi))))

end
end ShrincsGo
end Perennial
