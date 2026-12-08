import Shrincs.SemanticsConsistent

/-!
  # Regression guard for the semantics hypotheses

  The consistency result in `SemanticsConsistent.lean` covers the three
  semantics hypotheses of `wpVerify_of` as they are stated now. A wider
  hypothesis could be inconsistent; for example, a `uint32` slice step
  stated for every type, named ones included, would give a named type two
  different steps for one instruction. This module pins each hypothesis to
  its present statement and checks that the extended model supplies every
  argument of `wpVerify_of` other than `RecordApprovedSpec`. If a hypothesis
  is widened or `wpVerify_of` gains a semantics hypothesis, the build fails
  here, and the consistency result has to be redone before the change can
  land.

  The checks are `example`s, so this module adds no declarations.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo
namespace SemanticsModel

section props
variable [GooseExts] [GoLocalContext] [GoGlobalContext]

-- `SliceU32Semantics` is exactly the three steps, for `[]elem` and
-- `[n]elem` only.
example : SliceU32Semantics ↔
    ((∀ (elem : go.GoType) (p hi : val) (lo : w32),
        ⟦Slice (go.SliceType elem), (p, #lo, hi)⟧ ⤳[under]
          (Slice (go.SliceType elem) (p, #(W64 (uint.Z lo)), hi))) ∧
      (∀ (elem : go.GoType) (p : val) (lo : w64) (hi : w32),
        ⟦Slice (go.SliceType elem), (p, #lo, #hi)⟧ ⤳[under]
          (Slice (go.SliceType elem) (p, #lo, #(W64 (uint.Z hi))))) ∧
      (∀ (n : Int) (elem : go.GoType) (p hi : val) (lo : w32),
        ⟦Slice (go.ArrayType n elem), (p, #lo, hi)⟧ ⤳[under]
          (Slice (go.ArrayType n elem) (p, #(W64 (uint.Z lo)), hi)))) :=
  ⟨fun h => ⟨h.low, h.high, h.lowArray⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

-- `ArrayEqSemantics` is exactly `==` on `[16]byte`.
example : ArrayEqSemantics = ∀ (v1 v2 : GoArray w8 16),
    ⟦GoOp GoEquals (go.ArrayType 16 go.byte), (#v1, #v2)⟧ ⤳[under] #(decide (v1 = v2)) :=
  rfl

end props

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

-- `SliceToNodeContract` is exactly the triple for `node(s)` on 16 bytes.
example : SliceToNodeContract (GF := GF) = ∀ (s : GoSlice) (bs : List w8) (dq : DFrac),
    bs.length = 16 →
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte) node.ty))) (Val #s))
    {{ RET #(array.mk 16 bs : GoArray w8 16); s ↦*{dq} bs }} :=
  rfl

-- The extended model supplies every argument of `wpVerify_of` except
-- `RecordApprovedSpec`, which stays a hypothesis. The ascription makes the
-- binder after `HE` the message slice, so a hypothesis added after `HE`
-- fails here.
example (hU : UnderlyingIdempotent (heapCtx hG)) (K : ShrincsCode)
    (KS : TxscriptHash.S256Go.Sha256Code) (E : TxscriptHash.S256Go.GenericSha256Executed)
    (M : Sha256MarshalCode)
    (hR : @TxscriptHash.S256Go.RecordApprovedSpec _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU)) : True := by
  obtain ⟨-, K', KS', E', M', HS, HC, HE⟩ := semanticsHypotheses_consistent hU K KS E M
  have : ∀ (msg sig ctx : GoSlice) (m s c : List UInt8), _ :=
    @wpVerify_of _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice)
      (semanticsExtend nodeOfSlice hU) K' KS' E' hR M' HS HC HE
  trivial

end heap

end SemanticsModel
end ShrincsGo
end Perennial
