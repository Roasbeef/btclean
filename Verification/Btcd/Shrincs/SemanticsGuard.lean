import Shrincs.SemanticsConsistent
import Shrincs.GenerateKey
import Shrincs.Sign
import Shrincs.SignVerify

/-!
  # Regression guard for the semantics hypotheses

  The consistency results in `SemanticsConsistent.lean` cover the three
  semantics hypotheses of `wpVerify_of`, `wpGenerateKey_of` and `wpSign_of`
  as they are stated now. A wider hypothesis could be inconsistent; for
  example, a `uint32` slice step stated for every type, named ones included,
  would give a named type two different steps for one instruction. This
  module pins each hypothesis to its present statement and checks that the
  extended model supplies every argument of the three headlines, and of the
  composed `wpGenerateSignVerify`, other than `RecordApprovedSpec` and, for
  `wpSign_of` and `wpGenerateSignVerify`, `GodebugFips140NotOnly`.

  Each headline check applies the theorem to all of its arguments, each
  bound with its present type, and ascribes the result a separation-logic
  entailment. A hypothesis added in any position, the last included, then
  either meets an argument of another type or leaves a `∀` where the
  entailment is expected, and an existing hypothesis replaced by one of a
  different type no longer accepts the typed argument. So if a semantics
  hypothesis or code bundle is widened, a headline gains a hypothesis, or a
  hypothesis is restated, the build fails here, and the consistency result
  has to be redone before the change can land.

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
-- `RecordApprovedSpec`, which stays a hypothesis. The function takes every
-- remaining argument of `wpVerify_of`, each typed as the headline states it,
-- and the result is ascribed a separation-logic entailment. A hypothesis
-- added anywhere, a trailing one after `hsf` included, either meets a binder
-- of another type or leaves a `∀` where the entailment is expected, and a
-- restated hypothesis no longer matches its typed binder; both fail here.
example (hU : UnderlyingIdempotent (heapCtx hG)) (K : ShrincsCode)
    (KS : TxscriptHash.S256Go.Sha256Code) (E : TxscriptHash.S256Go.GenericSha256Executed)
    (M : Sha256MarshalCode)
    (hR : @TxscriptHash.S256Go.RecordApprovedSpec _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU)) : True := by
  obtain ⟨-, K', KS', E', M', HS, HC, HE⟩ := semanticsHypotheses_consistent hU K KS E M
  have := fun (msg sig ctx : GoSlice) (m s c : List UInt8) (ds dq : DFrac) (hdq : ✓ dq) (pk : Loc)
      (pkSeed slRoot sfRoot : List UInt8) (hps : pkSeed.length = 16)
      (hsl : slRoot.length = 16) (hsf : sfRoot.length = 16) =>
    (@wpVerify_of _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice)
      (semanticsExtend nodeOfSlice hU) K' KS' E' hR M' HS HC HE msg sig ctx m s c ds dq hdq pk
      pkSeed slRoot sfRoot hps hsl hsf :
      Iris.BI.BIBase.Entails _ _)
  trivial

-- The extended model supplies every argument of `wpGenerateKey_of` except
-- `RecordApprovedSpec`, which stays a hypothesis. The function takes every
-- remaining argument of `wpGenerateKey_of`, each typed as the headline
-- states it, and the result is ascribed a separation-logic entailment, so a
-- hypothesis added anywhere, a trailing one included, or a restated one fails
-- here.
example (hU : UnderlyingIdempotent (heapCtx hG)) (K : ShrincsCode)
    (KS : TxscriptHash.S256Go.Sha256Code) (E : TxscriptHash.S256Go.GenericSha256Executed)
    (M : Sha256MarshalCode)
    (hR : @TxscriptHash.S256Go.RecordApprovedSpec _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU)) : True := by
  obtain ⟨-, K', KS', E', M', HS, -, -⟩ := semanticsHypotheses_consistent hU K KS E M
  have := fun (seed : GoSlice) (sd : List UInt8) (dq : DFrac) (st : Structure)
      (eSeed eS : GoInterface) (heS : eS ≠ interface.nil) =>
    (@wpGenerateKey_of _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice)
      (semanticsExtend nodeOfSlice hU) K' KS' E' hR M' HS seed sd dq st eSeed eS heS :
      Iris.BI.BIBase.Entails _ _)
  trivial

-- The extended model supplies every argument of `wpSign_of` except
-- `RecordApprovedSpec` and `GodebugFips140NotOnly`, which stay hypotheses.
-- `GodebugFips140NotOnly` does not mention the local context, so the one
-- hypothesis serves both models. The result is ascribed an entailment for the
-- same reason as above.
example (hU : UnderlyingIdempotent (heapCtx hG)) (K : ShrincsCode)
    (KS : TxscriptHash.S256Go.Sha256Code) (E : TxscriptHash.S256Go.GenericSha256Executed)
    (M : Sha256MarshalCode) (H : HmacCode) (P : PrfMsgCode)
    (hR : @TxscriptHash.S256Go.RecordApprovedSpec _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU))
    (hoff : TxscriptHash.GodebugFips140NotOnly) : True := by
  obtain ⟨-, K', KS', E', M', HS, HC, -, H', P'⟩ := signHypotheses_consistent hU K KS E M H P
  have := fun (msg ctx : GoSlice) (m c : List UInt8) (dq : DFrac) (hdq : ✓ dq) (sk : Loc)
      (sd : List UInt8) (hsd : sd.length = 48) (st : Structure) (seckey pubkey : List UInt8)
      (hk : BtcLean.Shrincs.shrincsKeygen sd (TxscriptCrypto.toU8 [st.Shape', st.Depth']) =
        .ok (seckey, pubkey))
      (opts : GoSlice) (ps : List (GoFunc × (SignOpts → SignOpts))) (dop : DFrac)
      (eCtx eG : GoInterface) (heG : eG ≠ interface.nil) =>
    (@wpSign_of _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice)
      (semanticsExtend nodeOfSlice hU) K' KS' E' hR M' HS HC P' H' hoff msg ctx m c dq hdq sk
      sd hsd st seckey pubkey hk opts ps dop eCtx eG heG :
      Iris.BI.BIBase.Entails _ _)
  trivial

-- The extended model supplies every argument of `wpGenerateSignVerify`
-- except `RecordApprovedSpec` and `GodebugFips140NotOnly`, as for `wpSign_of`.
-- The composed theorem is itself an entailment, so the result is ascribed one
-- for the same reason as above.
example (hU : UnderlyingIdempotent (heapCtx hG)) (K : ShrincsCode)
    (KS : TxscriptHash.S256Go.Sha256Code) (E : TxscriptHash.S256Go.GenericSha256Executed)
    (M : Sha256MarshalCode) (H : HmacCode) (P : PrfMsgCode)
    (hR : @TxscriptHash.S256Go.RecordApprovedSpec _ _ _ _ hlc GF
      (extendHeapGS hG nodeOfSlice) (semanticsExtend nodeOfSlice hU))
    (hoff : TxscriptHash.GodebugFips140NotOnly) : True := by
  obtain ⟨-, K', KS', E', M', HS, HC, HE, H', P'⟩ := signHypotheses_consistent hU K KS E M H P
  have := fun (seed : GoSlice) (sd : List UInt8) (hsd : sd.length = 48) (dsd : DFrac)
      (st : Structure)
      (hv : st.Shape' = W8 0 ∨ (st.Shape' = W8 1 ∧ st.Depth'.toNat ≤ 64))
      (msg ctx : GoSlice) (m c : List UInt8) (hc : c.length ≤ 255)
      (opts : GoSlice) (ps : List (GoFunc × (SignOpts → SignOpts))) (dop : DFrac)
      (eSeed eS eCtx eG : GoInterface) (heS : eS ≠ interface.nil) (heG : eG ≠ interface.nil) =>
    (@wpGenerateSignVerify _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice)
      (semanticsExtend nodeOfSlice hU) K' KS' E' hR M' HS HC HE P' H' hoff seed sd hsd dsd st hv
      msg ctx m c hc opts ps dop eSeed eS eCtx eG heS heG :
      Iris.BI.BIBase.Entails _ _)
  trivial

end heap

end SemanticsModel
end ShrincsGo
end Perennial
