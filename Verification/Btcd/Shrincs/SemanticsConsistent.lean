import Shrincs.Verify
import Shrincs.PrfMsg
import Shrincs.SemanticsModel

/-!
  # The semantics hypotheses of the SHRINCS headlines are consistent

  `wpVerify_of` takes three hypotheses about Go steps the pinned Perennial
  semantics leaves open: `SliceU32Semantics`, `SliceToNodeContract` and
  `ArrayEqSemantics`. `wpGenerateKey_of` takes `SliceU32Semantics`, and
  `wpSign_of` takes `SliceU32Semantics` and `SliceToNodeContract`. None
  follows from `go.Semantics`, whose step relation is an abstract field of
  the local context. This module shows they do not contradict it: from any
  ghost state whose local context satisfies `go.Semantics` (with an
  idempotent underlying-type function) and the code assumptions,
  `extendHeapGS` builds one that satisfies `go.Semantics`, the code
  assumptions and all three hypotheses.

  The extension is `extend L nodeOfSlice` from `SemanticsModel.lean`, and
  `nodeOfSlice` is Go's slice-to-array conversion: a panic for a slice
  shorter than 16, and otherwise a load of a `[16]byte` from the slice's base
  pointer. `SliceToNodeContract` is then proved as a triple from that step,
  by `sliceToNodeContract_of_step`, instead of being assumed.

  The code assumptions are carried over by `shrincs_transport`, which
  rebuilds a structure field by field and fails the build on a field it
  cannot transport. So `shrincsCode_extend` covers every field of
  `ShrincsCode`, the signing fields included, and `hmacCode_extend` covers
  `HmacCode` together with the `crypto.internal.fips140only.Assumptions`
  bundle it holds.

  The result is relative: it assumes a model of `go.Semantics`, which
  Perennial does not provide. It leaves out two non-code hypotheses.
  `RecordApprovedSpec`, taken by all three headlines, is a triple about the
  body of `fips140.RecordApproved`, and a triple is not carried from one
  context to another by the field-by-field transport used here.
  `GodebugFips140NotOnly`, taken by `wpSign_of`, says the opaque constant
  `crypto.fips140.godebugFips140` is not `only`. It does not mention the
  local context, so it is the same proposition in both models and needs no
  transport; it is a fact about the process environment that no model of
  the step relation can supply, so it stays a hypothesis.

  Checked claims:
  - `semanticsHypotheses_consistent`: in the extended ghost state, the step
    relation agrees with the original one outside the added steps, the four
    code assumptions hold, and `SliceU32Semantics`, `SliceToNodeContract` and
    `ArrayEqSemantics` hold. This covers `wpVerify_of` and
    `wpGenerateKey_of`.
  - `signHypotheses_consistent`: the same, and the HMAC and randomizer code
    assumptions also hold. This covers `wpSign_of`.
  - `sliceU32Semantics_extend`, `arrayEqSemantics_extend`,
    `sliceToNodeContract_extend`: each hypothesis in the extended context.
  - `sliceToNodeContract_of_step`: `SliceToNodeContract` from the conversion
    step to `nodeOfSlice`, in any context that has that step.
  - `shrincsCode_extend`, `sha256Code_extend`,
    `genericSha256Executed_extend`, `sha256MarshalCode_extend`,
    `hmacCode_extend`, `prfMsgCode_extend`: the code assumptions carry over
    to the extended context.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.shrincs

namespace ShrincsGo
namespace SemanticsModel

section steps
variable [GooseExts] [GoGlobalContext]

/-- The result of Go's conversion of a slice to `[16]byte`: a panic when the
slice is shorter than 16, and otherwise a load of a `[16]byte` from the
slice's base pointer. -/
noncomputable def nodeOfSlice (s : GoSlice) : Expr :=
  if sint.Z s.len < 16 then Panic "cannot convert slice to array"
  else gl(![go.GoType.ArrayType 16 go.byte] #s.ptr)

/-- A deterministic pure step is a tagged one, for any tag. -/
theorem isGoStepPureDetTagged_of {lc : GoLocalContext} {tag : Tag} {i : GoInstruction}
    {a : val} {e : Expr} (h : @go.IsGoStepPureDet _ lc _ i a e) :
    @go.IsGoStepPureDetTagged _ lc _ tag i a e :=
  ⟨h⟩

variable [L : GoLocalContext] [sem : go.Semantics]

include sem in
/-- In a context satisfying `go.Semantics`, the underlying type of a slice
type is itself. -/
theorem underlying_sliceType (elem : go.GoType) :
    L.typeFns.underlying (go.SliceType elem) = go.SliceType elem :=
  (inferInstance : go.IsUnderlying (go.SliceType elem) (go.SliceType elem)).is_underlying

include sem in
/-- In a context satisfying `go.Semantics`, the underlying type of an array
type is itself. -/
theorem underlying_arrayType (n : Int) (elem : go.GoType) :
    L.typeFns.underlying (go.ArrayType n elem) = go.ArrayType n elem :=
  (inferInstance : go.IsUnderlying (go.ArrayType n elem) (go.ArrayType n elem)).is_underlying

include sem in
/-- **`SliceU32Semantics` holds in the extended context.** In `extend L conv`,
for a context `L` satisfying `go.Semantics`, slicing `[]elem` or `[n]elem`
with a `uint32` bound steps to slicing with the `int` of the same value. -/
theorem sliceU32Semantics_extend (conv : GoSlice → Expr) :
    @SliceU32Semantics _ (extend L conv) _ := by
  refine @SliceU32Semantics.mk _ (extend L conv) _ ?_ ?_ ?_
  · intro elem p hi lo
    exact isGoStepPureDetTagged_of (isGoStepPureDet_of_addedStep conv
      (.sliceLow _ p hi lo rfl rfl (by rw [underlying_sliceType])
        (by rw [underlying_sliceType]; exact Or.inl ⟨elem, rfl⟩)) (fun _ _ _ => rfl))
  · intro elem p lo hi
    exact isGoStepPureDetTagged_of (isGoStepPureDet_of_addedStep conv
      (.sliceHigh _ elem p lo hi rfl rfl (by rw [underlying_sliceType])
        (underlying_sliceType elem)) (fun _ _ _ => rfl))
  · intro n elem p hi lo
    exact isGoStepPureDetTagged_of (isGoStepPureDet_of_addedStep conv
      (.sliceLow _ p hi lo rfl rfl (by rw [underlying_arrayType])
        (by rw [underlying_arrayType]; exact Or.inr ⟨n, elem, rfl⟩)) (fun _ _ _ => rfl))

include sem in
/-- **`ArrayEqSemantics` holds in the extended context.** In `extend L conv`,
for a context `L` satisfying `go.Semantics`, `==` on two `[16]byte` values
steps to whether they are equal. -/
theorem arrayEqSemantics_extend (conv : GoSlice → Expr) :
    @ArrayEqSemantics _ (extend L conv) _ := by
  intro v1 v2
  exact isGoStepPureDetTagged_of (isGoStepPureDet_of_addedStep conv
    (.arrayEq _ v1 v2 rfl rfl rfl (underlying_arrayType 16 go.byte)) (fun _ _ _ => rfl))

include sem in
/-- In a context satisfying `go.Semantics` and the SHRINCS code assumptions,
the underlying type of `node` is `[16]byte`. -/
theorem underlying_node [GoSemanticsFunctions] (K : ShrincsCode) :
    L.typeFns.underlying node.ty = go.ArrayType 16 go.byte := by
  have h := K.node_type.underlying.underlying_unfold
  exact h.trans (underlying_arrayType 16 go.byte)

/-- **The SHRINCS code assumptions hold in the extended context.** They hold
in `extend L conv` with the semantics `semanticsExtend` when they hold in
`L`. -/
theorem shrincsCode_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (K : ShrincsCode) : @ShrincsCode _ _ (extend L conv) (semanticsExtend conv hU).sem_fn := by
  shrincs_transport L, conv, hU, K

/-- **The SHA-256 code assumptions hold in the extended context.** They hold
in `extend L conv` with the semantics `semanticsExtend` when they hold in
`L`. -/
theorem sha256Code_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (KS : TxscriptHash.S256Go.Sha256Code) :
    @TxscriptHash.S256Go.Sha256Code _ _ (extend L conv) (semanticsExtend conv hU).sem_fn := by
  shrincs_transport L, conv, hU, KS

/-- **The generic SHA-256 is executed in the extended context.** The
assumption holds in `extend L conv` with the semantics `semanticsExtend` when
it holds in `L`. -/
theorem genericSha256Executed_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (E : TxscriptHash.S256Go.GenericSha256Executed) :
    @TxscriptHash.S256Go.GenericSha256Executed _ _ (extend L conv)
      (semanticsExtend conv hU).sem_fn := by
  shrincs_transport L, conv, hU, E

/-- **The SHA-256 marshalling code assumptions hold in the extended
context.** They hold in `extend L conv` with the semantics `semanticsExtend`
when they hold in `L`. -/
theorem sha256MarshalCode_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (M : Sha256MarshalCode) :
    @Sha256MarshalCode _ _ (extend L conv) (semanticsExtend conv hU).sem_fn := by
  shrincs_transport L, conv, hU, M

/-- **The HMAC code assumptions hold in the extended context.** They hold in
`extend L conv` with the semantics `semanticsExtend` when they hold in `L`. -/
theorem hmacCode_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (H : HmacCode) : @HmacCode _ _ (extend L conv) (semanticsExtend conv hU).sem_fn := by
  shrincs_transport L, conv, hU, H

/-- **The randomizer code assumptions hold in the extended context.** They
hold in `extend L conv` with the semantics `semanticsExtend` when they hold in
`L`. -/
theorem prfMsgCode_extend (conv : GoSlice → Expr) (hU : UnderlyingIdempotent L)
    (P : PrfMsgCode) : @PrfMsgCode _ _ (extend L conv) (semanticsExtend conv hU).sem_fn := by
  shrincs_transport L, conv, hU, P

end steps

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors}

/-- The Go local context of the ghost state `hG`. -/
abbrev heapCtx (hG : HeapGS hlc GF) : GoLocalContext :=
  hG.goose_localGS.goose_go_local_context

/-- The ghost state `hG` with its Go local context replaced by
`extend L conv`, where `L` is `hG`'s local context. -/
@[reducible] def extendHeapGS (hG : HeapGS hlc GF) (conv : GoSlice → Expr) : HeapGS hlc GF where
  goose_globalGS := hG.goose_globalGS
  goose_localGS := { hG.goose_localGS with
    goose_go_local_context := extend hG.goose_localGS.goose_go_local_context conv }

variable [hG : HeapGS hlc GF] [sem : go.Semantics]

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

/-- **`SliceToNodeContract` from a conversion step.** If converting any slice
from `[]byte` to `node` steps to `nodeOfSlice s`, then `node(s)` of a slice
owning 16 bytes returns those bytes as a `node` and gives the slice back. -/
theorem sliceToNodeContract_of_step
    (h : ∀ s : GoSlice, ⟦Convert (go.GoType.SliceType go.byte) node.ty, #s⟧ ⤳ nodeOfSlice s) :
    SliceToNodeContract (GF := GF) := by
  intro s bs dq hlen
  iintro %Φ Hs HΦ
  have := h s
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  have h16 : sint.Z s.len = 16 := by
    have h1 := Hl.1; have h2 := Hl.2
    simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  have hne : bs ≠ [] := by intro h; simp [h] at hlen
  icases ownSlice_array_acc s bs dq hne $$ Hs with ⟨Ha, Hb⟩
  unfold nodeOfSlice
  rw [h16]
  simp only [show ¬ ((16 : Int) < 16) from by omega, ↓reduceIte]
  wp_auto
  iapply HΦ
  iapply Hb $$ Ha

/-- **`SliceToNodeContract` holds in the extended context.** With the local
context extended by `nodeOfSlice`, and given that `node`'s underlying type is
`[16]byte`, `node(s)` of a slice owning 16 bytes returns those bytes and
gives the slice back. -/
theorem sliceToNodeContract_extend (hU : UnderlyingIdempotent (heapCtx hG))
    (hnode : (heapCtx hG).typeFns.underlying node.ty = go.ArrayType 16 go.byte) :
    @SliceToNodeContract _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice)
      (semanticsExtend nodeOfSlice hU) := by
  apply @sliceToNodeContract_of_step _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice)
    (semanticsExtend nodeOfSlice hU)
  intro s
  exact isGoStepPureDet_of_addedStep nodeOfSlice
    (.convertNode _ _ s rfl rfl rfl (underlying_sliceType _) hnode) (fun _ _ _ => rfl)

/-- **The semantics hypotheses are consistent relative to `go.Semantics`.**
Take any ghost state `hG` whose Go local context `L` satisfies `go.Semantics`
with an idempotent underlying-type function, and in which the SHRINCS,
SHA-256 and SHA-256 marshalling code assumptions hold. Replace `L` by
`extend L nodeOfSlice` and nothing else. Then:

- the new step relation is `L`'s at every instruction and argument outside
  the added steps;
- the four code assumptions still hold, with the semantics
  `semanticsExtend`;
- `SliceU32Semantics`, `SliceToNodeContract` and `ArrayEqSemantics` hold.

So every hypothesis of `wpVerify_of` other than `RecordApprovedSpec` holds
together in a model of `go.Semantics` built from any model of `go.Semantics`
and the code assumptions with an idempotent underlying-type function. The
theorem says nothing about `RecordApprovedSpec`, a triple for a function
body this transport does not reach, and nothing about whether a model of
`go.Semantics` exists: Perennial provides none. -/
theorem semanticsHypotheses_consistent (hU : UnderlyingIdempotent (heapCtx hG))
    (K : ShrincsCode) (KS : TxscriptHash.S256Go.Sha256Code)
    (E : TxscriptHash.S256Go.GenericSha256Executed) (M : Sha256MarshalCode) :
    (∀ i a, NotCovered (heapCtx hG) nodeOfSlice i a →
      (heapCtx (extendHeapGS hG nodeOfSlice)).is_go_step_pure i a =
        (heapCtx hG).is_go_step_pure i a) ∧
    @ShrincsCode _ _ (heapCtx (extendHeapGS hG nodeOfSlice))
      (semanticsExtend nodeOfSlice hU).sem_fn ∧
    @TxscriptHash.S256Go.Sha256Code _ _ (heapCtx (extendHeapGS hG nodeOfSlice))
      (semanticsExtend nodeOfSlice hU).sem_fn ∧
    @TxscriptHash.S256Go.GenericSha256Executed _ _ (heapCtx (extendHeapGS hG nodeOfSlice))
      (semanticsExtend nodeOfSlice hU).sem_fn ∧
    @Sha256MarshalCode _ _ (heapCtx (extendHeapGS hG nodeOfSlice))
      (semanticsExtend nodeOfSlice hU).sem_fn ∧
    @SliceU32Semantics _ (heapCtx (extendHeapGS hG nodeOfSlice)) _ ∧
    @SliceToNodeContract _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice)
      (semanticsExtend nodeOfSlice hU) ∧
    @ArrayEqSemantics _ (heapCtx (extendHeapGS hG nodeOfSlice)) _ :=
  ⟨fun i a h => extend_step_of_notCovered _ nodeOfSlice i a h,
    shrincsCode_extend nodeOfSlice hU K, sha256Code_extend nodeOfSlice hU KS,
    genericSha256Executed_extend nodeOfSlice hU E, sha256MarshalCode_extend nodeOfSlice hU M,
    sliceU32Semantics_extend nodeOfSlice,
    sliceToNodeContract_extend hU (underlying_node K),
    arrayEqSemantics_extend nodeOfSlice⟩

/-- **The signing hypotheses are consistent relative to `go.Semantics`.**
Take any ghost state `hG` whose Go local context `L` satisfies `go.Semantics`
with an idempotent underlying-type function, and in which the SHRINCS,
SHA-256, SHA-256 marshalling, HMAC and randomizer code assumptions hold.
Replace `L` by `extend L nodeOfSlice` and nothing else. Then everything
`semanticsHypotheses_consistent` concludes holds, and the HMAC and randomizer
code assumptions also hold, with the semantics `semanticsExtend`.

So every hypothesis of `wpSign_of` other than `RecordApprovedSpec` and
`GodebugFips140NotOnly` holds together in the extended model.
`GodebugFips140NotOnly` does not mention the local context, so it is the same
proposition in both models; it is a fact about the process environment and
stays a hypothesis. -/
theorem signHypotheses_consistent (hU : UnderlyingIdempotent (heapCtx hG))
    (K : ShrincsCode) (KS : TxscriptHash.S256Go.Sha256Code)
    (E : TxscriptHash.S256Go.GenericSha256Executed) (M : Sha256MarshalCode)
    (H : HmacCode) (P : PrfMsgCode) :
    (∀ i a, NotCovered (heapCtx hG) nodeOfSlice i a →
      (heapCtx (extendHeapGS hG nodeOfSlice)).is_go_step_pure i a =
        (heapCtx hG).is_go_step_pure i a) ∧
    @ShrincsCode _ _ (heapCtx (extendHeapGS hG nodeOfSlice))
      (semanticsExtend nodeOfSlice hU).sem_fn ∧
    @TxscriptHash.S256Go.Sha256Code _ _ (heapCtx (extendHeapGS hG nodeOfSlice))
      (semanticsExtend nodeOfSlice hU).sem_fn ∧
    @TxscriptHash.S256Go.GenericSha256Executed _ _ (heapCtx (extendHeapGS hG nodeOfSlice))
      (semanticsExtend nodeOfSlice hU).sem_fn ∧
    @Sha256MarshalCode _ _ (heapCtx (extendHeapGS hG nodeOfSlice))
      (semanticsExtend nodeOfSlice hU).sem_fn ∧
    @SliceU32Semantics _ (heapCtx (extendHeapGS hG nodeOfSlice)) _ ∧
    @SliceToNodeContract _ _ _ _ hlc GF (extendHeapGS hG nodeOfSlice)
      (semanticsExtend nodeOfSlice hU) ∧
    @ArrayEqSemantics _ (heapCtx (extendHeapGS hG nodeOfSlice)) _ ∧
    @HmacCode _ _ (heapCtx (extendHeapGS hG nodeOfSlice))
      (semanticsExtend nodeOfSlice hU).sem_fn ∧
    @PrfMsgCode _ _ (heapCtx (extendHeapGS hG nodeOfSlice))
      (semanticsExtend nodeOfSlice hU).sem_fn := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := semanticsHypotheses_consistent hU K KS E M
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hmacCode_extend nodeOfSlice hU H,
    prfMsgCode_extend nodeOfSlice hU P⟩

end heap

end SemanticsModel
end ShrincsGo
end Perennial
