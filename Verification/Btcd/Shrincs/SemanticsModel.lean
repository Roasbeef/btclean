import Shrincs.GoSemantics

/-!
  # A model extension for the three semantics hypotheses

  Perennial's Go semantics `go.Semantics` is a class over an abstract step
  relation: `GoLocalContext.is_go_step_pure`, a field of the local context,
  is constrained only by the rules the semantics classes state. Perennial
  ships no instance of `go.Semantics`; every proof assumes one. So the most
  that can be shown about the hypotheses `SliceU32Semantics`,
  `ArrayEqSemantics` and `SliceToNodeContract` is relative consistency: any
  context that satisfies `go.Semantics` can be changed into one that still
  satisfies it and also has the steps the hypotheses describe.

  This module builds that change. `AddedStep U conv` lists the new steps:
  slicing a type whose underlying type is `[]elem` or `[n]elem` with a
  `uint32` low bound, or one whose underlying type is `[]elem` with an `int`
  low bound and a `uint32` high bound; `==` on a type whose underlying type
  is `[16]byte`; and converting a slice from a type whose underlying type is
  `[]byte` to one whose underlying type is `[16]byte`, which steps to
  `conv s`. Each added step is stated through the underlying type, so it
  agrees with Perennial's lifts from a named type to its underlying type.
  `extend L conv` is `L` with these steps added: at an instruction and
  argument with an added step, the step relation is the added one, and
  everywhere else it is `L`'s.

  `semanticsExtend` proves that `extend L conv` satisfies `go.Semantics`
  whenever `L` does and `L`'s underlying-type function is idempotent, as
  Go's is. The proof transports every field of `go.Semantics` from `L`:

  - A field that does not mention the step relation is reused unchanged.
  - A step rule at a point with no added step carries over, because the
    two step relations agree there. The tactic `shrincs_not_covered` shows
    that each rule's instruction and argument have no added step, from the
    instruction, the argument's literal shape, and the underlying types the
    rule's premises or Perennial's instances fix.
  - The three lift rules `slice_underlying`, `go_op_underlying` and
    `convert_underlying` are the only rules that can reach a point with an
    added step. They hold because an added step at a type and at its
    underlying type are the same step (`slice_underlying_extend` and the
    two theorems after it).

  The meta procedure `transportContext` that builds the transport only
  produces a proof term; the kernel checks that term, so the procedure is
  not trusted. It fails with an error, never with `sorry`, on a field it
  cannot transport, so a new rule in a Perennial update that reaches an
  added step breaks the build here.

  Checked claims:
  - `semanticsExtend`: `go.Semantics` holds in `extend L conv` when it holds
    in `L` and `L`'s underlying-type function is idempotent.
  - `extend_step_of_notCovered`: the extended step relation is `L`'s at
    every point without an added step.
  - `isGoStepPureDet_of_addedStep`: every added step is a deterministic
    pure step of the extended context.
  - `addedStep_det`: two added steps of one instruction on one argument
    have the same result.
  - `intoVal_w64_ne_w32`: a 64-bit word literal is never a 32-bit one, so
    the `uint32` slice bounds never meet Perennial's `int` ones.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace ShrincsGo
namespace SemanticsModel

section added
variable [GooseExts] [GoGlobalContext]

/-- A type is a slice type `[]elem` or an array type `[n]elem`. -/
def SliceOrArray (u : go.GoType) : Prop :=
  (∃ elem, u = go.GoType.SliceType elem) ∨ ∃ n elem, u = go.GoType.ArrayType n elem

/-- **The steps the semantics hypotheses add.** `AddedStep U conv i a e` says
the instruction `i` on the argument `a` steps to `e`, given an underlying-type
function `U` and the result `conv s` of converting the slice `s` to
`[16]byte`. -/
inductive AddedStep (U : go.GoType → go.GoType) (conv : GoSlice → Expr)
    (i : GoInstruction) (a : val) (e : Expr) : Prop
  /-- Slicing `t`, whose underlying type is a slice or array type, with a
  `uint32` low bound steps to slicing the underlying type with the `int` of
  the same value. -/
  | sliceLow (t : go.GoType) (p hi : val) (lo : w32) (hi_ : i = Slice t)
      (ha : a = glv((p, #lo, hi))) (he : e = gl(Slice (U t) (p, #(W64 (uint.Z lo)), hi)))
      (h : SliceOrArray (U t))
  /-- Slicing `t`, whose underlying type is a slice type, with an `int` low
  bound and a `uint32` high bound steps to slicing the underlying type with
  the `int` of the high bound. -/
  | sliceHigh (t elem : go.GoType) (p : val) (lo : w64) (hi : w32) (hi_ : i = Slice t)
      (ha : a = glv((p, #lo, #hi))) (he : e = gl(Slice (U t) (p, #lo, #(W64 (uint.Z hi)))))
      (h : U t = go.GoType.SliceType elem)
  /-- `==` at a type whose underlying type is `[16]byte`, on two `[16]byte`
  values, steps to whether they are equal. -/
  | arrayEq (t : go.GoType) (v1 v2 : GoArray w8 16) (hi_ : i = GoOp GoEquals t)
      (ha : a = glv((#v1, #v2))) (he : e = gl(#(decide (v1 = v2))))
      (h : U t = go.GoType.ArrayType 16 go.byte)
  /-- Converting the slice `s` from a type whose underlying type is `[]byte`
  to a type whose underlying type is `[16]byte` steps to `conv s`. -/
  | convertNode (f t : go.GoType) (s : GoSlice) (hi_ : i = Convert f t) (ha : a = #s)
      (he : e = conv s) (hf : U f = go.GoType.SliceType go.byte)
      (ht : U t = go.GoType.ArrayType 16 go.byte)

/-- The instruction `i` on the argument `a` has an added step. -/
def Covered (U : go.GoType → go.GoType) (conv : GoSlice → Expr) (i : GoInstruction)
    (a : val) : Prop :=
  ∃ e, AddedStep U conv i a e

/-- The instruction `i` on the argument `a` has no added step under `L`'s
underlying-type function. -/
abbrev NotCovered (L : GoLocalContext) (conv : GoSlice → Expr) (i : GoInstruction)
    (a : val) : Prop :=
  ¬ Covered L.typeFns.underlying conv i a

/-- **The extended local context.** It has `L`'s type functions, and a step
relation that is the added step at a point with one and `L`'s step relation
everywhere else. -/
@[instance_reducible] def extend (L : GoLocalContext) (conv : GoSlice → Expr) :
    GoLocalContext where
  is_go_step_pure i a e :=
    (Covered L.typeFns.underlying conv i a ∧ AddedStep L.typeFns.underlying conv i a e) ∨
    (¬ Covered L.typeFns.underlying conv i a ∧ L.is_go_step_pure i a e)
  typeFns := L.typeFns

/-- `L`'s underlying-type function is idempotent: the underlying type of an
underlying type is itself. -/
abbrev UnderlyingIdempotent (L : GoLocalContext) : Prop :=
  ∀ t, L.typeFns.underlying (L.typeFns.underlying t) = L.typeFns.underlying t

/-- At an instruction and argument without an added step, the extended step
relation is `L`'s. -/
theorem extend_step_of_notCovered (L : GoLocalContext) (conv : GoSlice → Expr)
    (i : GoInstruction) (a : val) (h : NotCovered L conv i a) :
    (extend L conv).is_go_step_pure i a = L.is_go_step_pure i a := by
  funext e
  change ((Covered L.typeFns.underlying conv i a ∧ _) ∨ (¬ _ ∧ _)) = _
  simp [h]

/-- Two local contexts whose step relations agree at `i` and `a` have the
same `IsGoStep` there. -/
theorem isGoStep_congr (L L' : GoLocalContext) (i : GoInstruction) (a : val)
    (h : L'.is_go_step_pure i a = L.is_go_step_pure i a) :
    @IsGoStep _ _ L' i a = @IsGoStep _ _ L i a := by
  funext e s s'
  unfold IsGoStep
  split <;> simp only [h]

/-- A deterministic pure step of `L` is one of `L'` when the two step
relations agree at its instruction and argument. -/
theorem isGoStepPureDet_of_step_eq (L L' : GoLocalContext) {i : GoInstruction} {a : val}
    {e : Expr} (h : L'.is_go_step_pure i a = L.is_go_step_pure i a)
    (H : @go.IsGoStepPureDet _ L _ i a e) : @go.IsGoStepPureDet _ L' _ i a e := by
  have h2 := isGoStep_congr L L' i a h
  refine @go.IsGoStepPureDet.mk _ L' _ i a e ?_ ?_
  · intro s s' e'; rw [h2, h]; exact H.isGoStep_det s s' e'
  · rw [h]; exact H.isGoStep_pure_det

/-- A deterministic pure step of `L` at a point without an added step is one
of the extended context. -/
theorem isGoStepPureDet_extend (L : GoLocalContext) (conv : GoSlice → Expr)
    {i : GoInstruction} {a : val} {e : Expr} (h : NotCovered L conv i a)
    (H : @go.IsGoStepPureDet _ L _ i a e) : @go.IsGoStepPureDet _ (extend L conv) _ i a e :=
  isGoStepPureDet_of_step_eq L _ (extend_step_of_notCovered L conv i a h) H

/-- A deterministic pure step of the extended context at a point without an
added step is one of `L`. -/
theorem isGoStepPureDet_restrict (L : GoLocalContext) (conv : GoSlice → Expr)
    {i : GoInstruction} {a : val} {e : Expr} (h : NotCovered L conv i a)
    (H : @go.IsGoStepPureDet _ (extend L conv) _ i a e) : @go.IsGoStepPureDet _ L _ i a e :=
  isGoStepPureDet_of_step_eq _ L (extend_step_of_notCovered L conv i a h).symm H

/-- In a context where `IsGoStep` at `i` on `a` is the pure step relation, a
deterministic pure step at `i'` on `a` is one at `i` when the step relations
at `i` and `i'` on `a` are equal. -/
theorem isGoStepPureDet_of_same_step (lc : GoLocalContext) {i i' : GoInstruction} {a : val}
    {e : Expr}
    (hI : ∀ e s s', @IsGoStep _ _ lc i a e s s' = (lc.is_go_step_pure i a e ∧ s = s'))
    (hs : lc.is_go_step_pure i a = lc.is_go_step_pure i' a)
    (H : @go.IsGoStepPureDet _ lc _ i' a e) : @go.IsGoStepPureDet _ lc _ i a e := by
  refine @go.IsGoStepPureDet.mk _ lc _ i a e ?_ ?_
  · intro s s' e'; rw [hI]
  · rw [hs]; exact H.isGoStep_pure_det

/-- **Lifting in the extended context.** Suppose `IsGoStep` at `i` is the
pure step relation, `i` and `i'` on `a` have the same added steps, and `L`
turns a deterministic step at `i'` into one at `i`. Then the extended context
turns a deterministic step at `i'` into one at `i`. -/
theorem isGoStepPureDet_lift (L : GoLocalContext) (conv : GoSlice → Expr)
    {i i' : GoInstruction} {a : val} {e : Expr}
    (hI : ∀ lc e s s', @IsGoStep _ _ lc i a e s s' = (lc.is_go_step_pure i a e ∧ s = s'))
    (hiff : ∀ e, AddedStep L.typeFns.underlying conv i a e ↔
      AddedStep L.typeFns.underlying conv i' a e)
    (horig : @go.IsGoStepPureDet _ L _ i' a e → @go.IsGoStepPureDet _ L _ i a e)
    (H : @go.IsGoStepPureDet _ (extend L conv) _ i' a e) :
    @go.IsGoStepPureDet _ (extend L conv) _ i a e := by
  have hc : Covered L.typeFns.underlying conv i a ↔ Covered L.typeFns.underlying conv i' a :=
    exists_congr hiff
  by_cases h : Covered L.typeFns.underlying conv i' a
  · refine isGoStepPureDet_of_same_step _ (hI _) ?_ H
    funext e'
    change ((Covered L.typeFns.underlying conv i a ∧ _) ∨ (¬ _ ∧ _)) =
      ((Covered L.typeFns.underlying conv i' a ∧ _) ∨ (¬ _ ∧ _))
    simp [hc, h, hiff]
  · exact isGoStepPureDet_extend L conv (fun h' => h (hc.mp h'))
      (horig (isGoStepPureDet_restrict L conv h H))


end added

/-- If every element satisfying `P` satisfies `Q`, then every element of a
list all of whose elements satisfy `P` satisfies `Q`. -/
theorem tcforall_imp {A : Type} {P Q : A → Prop} (h : ∀ x, P x → Q x) :
    ∀ {l : List A}, TCForall P l → TCForall Q l
  | [], _ => TCForall.nil
  | _ :: _, H => by
    cases H with
    | cons => exact @TCForall.cons _ _ _ _ (h _ ‹_›) (tcforall_imp h ‹_›)

section plain
variable [GooseExts]

mutual
/-- A plain layout in one local context is one in any other with the same
type functions. -/
theorem plainLayout_congr {L1 L2 : GoLocalContext} (h : L1.typeFns = L2.typeFns) :
    ∀ {t : go.GoType} {s a : Nat}, @go.PlainLayout _ L1 t s a → @go.PlainLayout _ L2 t s a
  | _, _, _, @go.PlainLayout.scalar _ .(L1) t w hs => @go.PlainLayout.scalar _ L2 t w hs
  | _, _, _, @go.PlainLayout.array _ .(L1) n e s a h1 h2 =>
    @go.PlainLayout.array _ L2 n e s a (plainLayout_congr h h1) h2
  | _, _, _, @go.PlainLayout.struct _ .(L1) fds s a h1 h2 h3 =>
    @go.PlainLayout.struct _ L2 fds s a h1 (plainFields_congr h h2) h3
  | _, _, _, @go.PlainLayout.named _ .(L1) t u s a h1 h2 h3 =>
    @go.PlainLayout.named _ L2 t u s a (by change L2.typeFns.underlying t = u; rw [← h]; exact h1)
      h2 (plainLayout_congr h h3)
/-- A plain field layout in one local context is one in any other with the
same type functions. -/
theorem plainFields_congr {L1 L2 : GoLocalContext} (h : L1.typeFns = L2.typeFns) :
    ∀ {fds : List go.field_decl} {off stop a : Nat},
      @go.PlainFields _ L1 fds off stop a → @go.PlainFields _ L2 fds off stop a
  | _, _, _, _, @go.PlainFields.nil _ .(L1) off => @go.PlainFields.nil _ L2 off
  | _, _, _, _, @go.PlainFields.cons _ .(L1) fd fds off s a stop a' h1 h2 h3 h4 =>
    @go.PlainFields.cons _ L2 fd fds off s a stop a' (plainLayout_congr h h1) h2 h3
      (plainFields_congr h h4)
end

/-- A plain field offset in one local context is one in any other with the
same type functions. -/
theorem plainFieldOffset_congr {L1 L2 : GoLocalContext} (h : L1.typeFns = L2.typeFns) :
    ∀ {fds : List go.field_decl} {base : Nat} {f : GoString} {off : Nat},
      @go.PlainFieldOffset _ L1 fds base f off → @go.PlainFieldOffset _ L2 fds base f off
  | _, _, _, _, @go.PlainFieldOffset.here _ .(L1) fd fds base =>
    @go.PlainFieldOffset.here _ L2 fd fds base
  | _, _, _, _, @go.PlainFieldOffset.there _ .(L1) fd fds base s a f off h1 h2 h3 =>
    @go.PlainFieldOffset.there _ L2 fd fds base s a f off h1 (plainLayout_congr h h2)
      (plainFieldOffset_congr h h3)

end plain

section lifts
variable [GooseExts] [GoGlobalContext]

/-- Under an idempotent underlying-type function, slicing `t` and slicing its
underlying type have the same added steps. -/
theorem addedStep_slice_iff (L : GoLocalContext) (conv : GoSlice → Expr)
    (hU : UnderlyingIdempotent L) (t : go.GoType) (a : val) (e : Expr) :
    AddedStep L.typeFns.underlying conv (Slice t) a e ↔
      AddedStep L.typeFns.underlying conv (Slice (L.typeFns.underlying t)) a e := by
  constructor
  · rintro (⟨t0, p, hi, lo, hi_, ha, he, h⟩ | ⟨t0, elem, p, lo, hi, hi_, ha, he, h⟩ |
      ⟨t0, v1, v2, hi_, ha, he, h⟩ | ⟨f, t0, s, hi_, ha, he, hf, ht⟩) <;> cases hi_
    · exact .sliceLow _ p hi lo rfl ha (by rw [he, hU]) (by rw [hU]; exact h)
    · exact .sliceHigh _ elem p lo hi rfl ha (by rw [he, hU]) (by rw [hU]; exact h)
  · rintro (⟨t0, p, hi, lo, hi_, ha, he, h⟩ | ⟨t0, elem, p, lo, hi, hi_, ha, he, h⟩ |
      ⟨t0, v1, v2, hi_, ha, he, h⟩ | ⟨f, t0, s, hi_, ha, he, hf, ht⟩) <;> cases hi_
    · exact .sliceLow t p hi lo rfl ha (by rw [he, hU]) (by rw [hU] at h; exact h)
    · exact .sliceHigh t elem p lo hi rfl ha (by rw [he, hU]) (by rw [hU] at h; exact h)

/-- Under an idempotent underlying-type function, an operator at `t` and at
its underlying type have the same added steps. -/
theorem addedStep_goOp_iff (L : GoLocalContext) (conv : GoSlice → Expr)
    (hU : UnderlyingIdempotent L) (o : GoOperator) (t : go.GoType) (a : val) (e : Expr) :
    AddedStep L.typeFns.underlying conv (GoOp o t) a e ↔
      AddedStep L.typeFns.underlying conv (GoOp o (L.typeFns.underlying t)) a e := by
  constructor
  · rintro (⟨t0, p, hi, lo, hi_, ha, he, h⟩ | ⟨t0, elem, p, lo, hi, hi_, ha, he, h⟩ |
      ⟨t0, v1, v2, hi_, ha, he, h⟩ | ⟨f, t0, s, hi_, ha, he, hf, ht⟩) <;> cases hi_
    · exact .arrayEq _ v1 v2 rfl ha he (by rw [hU]; exact h)
  · rintro (⟨t0, p, hi, lo, hi_, ha, he, h⟩ | ⟨t0, elem, p, lo, hi, hi_, ha, he, h⟩ |
      ⟨t0, v1, v2, hi_, ha, he, h⟩ | ⟨f, t0, s, hi_, ha, he, hf, ht⟩) <;> cases hi_
    · exact .arrayEq t v1 v2 rfl ha he (by rw [hU] at h; exact h)

/-- Under an idempotent underlying-type function, a conversion between two
types and between their underlying types have the same added steps. -/
theorem addedStep_convert_iff (L : GoLocalContext) (conv : GoSlice → Expr)
    (hU : UnderlyingIdempotent L) (f t : go.GoType) (a : val) (e : Expr) :
    AddedStep L.typeFns.underlying conv (Convert f t) a e ↔
      AddedStep L.typeFns.underlying conv
        (Convert (L.typeFns.underlying f) (L.typeFns.underlying t)) a e := by
  constructor
  · rintro (⟨t0, p, hi, lo, hi_, ha, he, h⟩ | ⟨t0, elem, p, lo, hi, hi_, ha, he, h⟩ |
      ⟨t0, v1, v2, hi_, ha, he, h⟩ | ⟨f0, t0, s, hi_, ha, he, hf, ht⟩) <;> cases hi_
    · exact .convertNode _ _ s rfl ha he (by rw [hU]; exact hf) (by rw [hU]; exact ht)
  · rintro (⟨t0, p, hi, lo, hi_, ha, he, h⟩ | ⟨t0, elem, p, lo, hi, hi_, ha, he, h⟩ |
      ⟨t0, v1, v2, hi_, ha, he, h⟩ | ⟨f0, t0, s, hi_, ha, he, hf, ht⟩) <;> cases hi_
    · exact .convertNode f t s rfl ha he (by rw [hU] at hf; exact hf)
        (by rw [hU] at ht; exact ht)

/-- **`slice_underlying` in the extended context.** Slicing `t` has the
deterministic step that slicing its underlying type has. -/
theorem slice_underlying_extend (L : GoLocalContext) (conv : GoSlice → Expr)
    [sem : @go.Semantics _ L _] (hU : UnderlyingIdempotent L) :
    ∀ {t t_under : go.GoType} [@go.IsUnderlying _ (extend L conv) t t_under] (v : val)
      (e : Expr) [@go.IsGoStepPureDetTagged _ (extend L conv) _ under (Slice t_under) v e],
      @go.IsGoStepPureDet _ (extend L conv) _ (Slice t) v e := by
  intro t tu hu v e hp
  obtain ⟨hu⟩ := hu
  change L.typeFns.underlying t = tu at hu
  subst hu
  exact isGoStepPureDet_lift L conv (fun _ _ _ _ => rfl) (addedStep_slice_iff L conv hU t v)
    (fun h => @go.CoreSemantics.slice_underlying _ L _ _ _ t _ ⟨rfl⟩ v e ⟨h⟩)
    hp.isGoStep_det_internal

/-- **`go_op_underlying` in the extended context.** An operator at `t` has the
deterministic step that the operator at its underlying type has. -/
theorem go_op_underlying_extend (L : GoLocalContext) (conv : GoSlice → Expr)
    [sem : @go.Semantics _ L _] (hU : UnderlyingIdempotent L) :
    ∀ (o : GoOperator) {t t_under : go.GoType} [@go.IsUnderlying _ (extend L conv) t t_under]
      (v : val) (e : Expr)
      [@go.IsGoStepPureDetTagged _ (extend L conv) _ under (GoOp o t_under) v e],
      @go.IsGoStepPureDet _ (extend L conv) _ (GoOp o t) v e := by
  intro o t tu hu v e hp
  obtain ⟨hu⟩ := hu
  change L.typeFns.underlying t = tu at hu
  subst hu
  exact isGoStepPureDet_lift L conv (fun _ _ _ _ => rfl) (addedStep_goOp_iff L conv hU o t v)
    (fun h => @go.CoreSemantics.go_op_underlying _ L _ _ _ o t _ ⟨rfl⟩ v e ⟨h⟩)
    hp.isGoStep_det_internal

/-- **`convert_underlying` in the extended context.** A conversion between two
types has the deterministic step that the conversion between their
underlying types has. -/
theorem convert_underlying_extend (L : GoLocalContext) (conv : GoSlice → Expr)
    [sem : @go.Semantics _ L _] (hU : UnderlyingIdempotent L) :
    ∀ {from_ from_under «to» to_under : go.GoType}
      [@go.IsUnderlying _ (extend L conv) from_ from_under]
      [@go.IsUnderlying _ (extend L conv) «to» to_under] (v : val) (e : Expr)
      [@go.IsGoStepPureDetTagged _ (extend L conv) _ under (Convert from_under to_under) v e],
      @go.IsGoStepPureDet _ (extend L conv) _ (Convert from_ «to») v e := by
  intro f fu t tu hf ht v e hp
  obtain ⟨hf⟩ := hf
  obtain ⟨ht⟩ := ht
  change L.typeFns.underlying f = fu at hf
  change L.typeFns.underlying t = tu at ht
  subst hf ht
  exact isGoStepPureDet_lift L conv (fun _ _ _ _ => rfl)
    (addedStep_convert_iff L conv hU f t v)
    (fun h => @go.CoreSemantics.convert_underlying _ L _ _ _ f _ t _ ⟨rfl⟩ ⟨rfl⟩ v e ⟨h⟩)
    hp.isGoStep_det_internal

end lifts

section det
variable [GooseExts] [GoGlobalContext] [L : GoLocalContext] [sem : go.Semantics]

include sem in
/-- A 64-bit word literal is never a 32-bit word literal. -/
theorem intoVal_w64_ne_w32 (a : w64) (b : w32) : (#a : val) ≠ #b := by
  rw [go.intoVal_unfold w64, go.intoVal_unfold w32]; intro h; cases h

include sem in
/-- **The added steps are deterministic.** Two added steps of one instruction
on one argument have the same result. -/
theorem addedStep_det (conv : GoSlice → Expr) {i : GoInstruction} {a : val} {e1 e2 : Expr}
    (h1 : AddedStep L.typeFns.underlying conv i a e1)
    (h2 : AddedStep L.typeFns.underlying conv i a e2) : e1 = e2 := by
  have hne := intoVal_w64_ne_w32 (sem := sem)
  rcases h1 with ⟨t, p, hi, lo, rfl, rfl, rfl, h⟩ | ⟨t, elem, p, lo, hi, rfl, rfl, rfl, h⟩ |
      ⟨t, v1, v2, rfl, rfl, rfl, h⟩ | ⟨f, t, s, rfl, rfl, rfl, hf, ht⟩ <;>
    rcases h2 with ⟨t', p', hi', lo', hi_, ha, rfl, h'⟩ |
      ⟨t', elem', p', lo', hi', hi_, ha, rfl, h'⟩ | ⟨t', w1, w2, hi_, ha, rfl, h'⟩ |
      ⟨f', t', s', hi_, ha, rfl, hf', ht'⟩
  all_goals cases hi_
  · injection ha with ha hhi; injection ha with hp hlo
    rw [go.intoVal_inj hlo, hp, hhi]
  · injection ha with ha _; injection ha with _ hlo
    exact absurd hlo.symm (hne _ _)
  · injection ha with ha _; injection ha with _ hlo
    exact absurd hlo (hne _ _)
  · injection ha with ha hhi; injection ha with hp hlo
    rw [go.intoVal_inj hhi, go.intoVal_inj hlo, hp]
  · injection ha with h1 h2
    rw [go.intoVal_inj h1, go.intoVal_inj h2]
  · rw [go.intoVal_inj ha]

include sem in
/-- **Every added step is a step of the extended context.** An added step of
an instruction whose `IsGoStep` is its pure step relation is a deterministic
pure step of `extend L conv`. -/
theorem isGoStepPureDet_of_addedStep (conv : GoSlice → Expr) {i : GoInstruction} {a : val}
    {e : Expr} (h : AddedStep L.typeFns.underlying conv i a e)
    (hI : ∀ e s s', @IsGoStep _ _ (extend L conv) i a e s s' =
      ((extend L conv).is_go_step_pure i a e ∧ s = s')) :
    @go.IsGoStepPureDet _ (extend L conv) _ i a e := by
  have hc : Covered L.typeFns.underlying conv i a := ⟨e, h⟩
  have hs : (extend L conv).is_go_step_pure i a = Eq e := by
    funext e'
    change ((Covered L.typeFns.underlying conv i a ∧ _) ∨ (¬ _ ∧ _)) = _
    apply propext
    constructor
    · rintro (⟨_, h'⟩ | ⟨hn, _⟩)
      · exact addedStep_det conv h h'
      · exact absurd hc hn
    · rintro rfl; exact Or.inl ⟨hc, h⟩
  refine @go.IsGoStepPureDet.mk _ (extend L conv) _ i a e ?_ hs
  intro s s' e'; rw [hI]

end det

open Lean Meta Elab Tactic

/-- **Transport between the two contexts.** Closes the goal `g` with `src`,
whose type is the goal's type with `L` in place of `extend L conv`, or the
reverse. It recurses through foralls, structures, `TCForall`, `Exists` and
plain layouts. A deterministic step or a step-relation equation in the other
context goes through `isGoStepPureDet_extend`, `isGoStepPureDet_restrict` or
`extend_step_of_notCovered`, after `notCovered` proves the point has no added
step. A structure field whose full name `special` maps to a tactic is closed
by that tactic instead. Any other goal is an error. The result is a proof
term the kernel checks. -/
partial def transportContext (L conv : Lean.Expr) (notCovered : TacticM Unit)
    (special : Name → Option (TacticM Unit)) (g : MVarId) (src : Lean.Expr) :
    TacticM Unit := g.withContext do
  let G ← instantiateMVars (← g.getType)
  let S ← instantiateMVars (← inferType src)
  if ← withNewMCtxDepth (isDefEq S G) then
    g.assign src; return
  let Gw ← whnfR G
  if Gw.isForall then
    let (fv, g2) ← g.intro1P
    g2.withContext do
      let Sw ← whnf S
      let .forallE _ A _ _ := Sw | throwError "transportContext: source is not a forall: {S}"
      let xTy ← fv.getType
      let arg ← if ← withNewMCtxDepth (isDefEq A xTy) then pure (mkFVar fv) else
        let m ← mkFreshExprSyntheticOpaqueMVar A
        transportContext L conv notCovered special m.mvarId! (mkFVar fv)
        pure m
      transportContext L conv notCovered special g2 (mkApp src arg)
    return
  let ext ← mkAppM ``extend #[L, conv]
  let .const n _ := Gw.getAppFn | throwError "transportContext: unhandled goal {G}"
  if n == ``go.IsGoStepPureDet then
    let isFwd ← withNewMCtxDepth (isDefEq Gw.getAppArgs[1]! ext)
    let nc ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``NotCovered #[L, conv, Gw.getAppArgs[3]!, Gw.getAppArgs[4]!])
    setGoals [nc.mvarId!]; notCovered
    let lem := if isFwd then ``isGoStepPureDet_extend else ``isGoStepPureDet_restrict
    g.assign (← mkAppM lem #[L, conv, nc, src])
    return
  if n == ``Eq then
    let lhs := Gw.getAppArgs[1]!
    if lhs.getAppFn.isConstOf ``GoLocalContext.is_go_step_pure then
      let args := lhs.getAppArgs
      let isFwd ← withNewMCtxDepth (isDefEq args[1]! ext)
      let nc ← mkFreshExprSyntheticOpaqueMVar
        (← mkAppM ``NotCovered #[L, conv, args[2]!, args[3]!])
      setGoals [nc.mvarId!]; notCovered
      let e ← mkAppM ``extend_step_of_notCovered #[L, conv, args[2]!, args[3]!, nc]
      let e ← if isFwd then pure e else mkEqSymm e
      g.assign (← mkEqTrans e src)
      return
  if [``go.PlainLayout, ``go.PlainFields, ``go.PlainFieldOffset].contains n then
    let lem := if n == ``go.PlainLayout then ``plainLayout_congr else
      if n == ``go.PlainFields then ``plainFields_congr else ``plainFieldOffset_congr
    let gs ← g.apply (← mkConstWithFreshMVarLevels lem) { synthAssignedInstances := false }
    -- The premise that is not an equation takes `src`; the type-function
    -- equation then holds by `rfl`, since `extend` keeps `L`'s.
    let mut assigned := false
    for g' in gs do
      if (← g'.isAssigned) then continue
      let t ← instantiateMVars (← g'.getType)
      if !t.isEq && !assigned then
        if ← isDefEq t (← inferType src) then
          g'.assign src; assigned := true
    unless assigned do throwError "transportContext: no source for {G}"
    for g' in gs do
      if (← g'.isAssigned) then continue
      g'.refl
    return
  if [``TCForall, ``Exists].contains n then
    let lem := if n == ``TCForall then ``tcforall_imp else ``Exists.imp
    let gs ← g.apply (← mkConstWithFreshMVarLevels lem) { synthAssignedInstances := false }
    -- The premise that is not a forall takes `src`; it fixes the source
    -- predicate, and the forall premise is then transported pointwise.
    for g' in gs do
      if (← g'.isAssigned) then continue
      let t ← instantiateMVars (← g'.getType)
      unless t.isForall do
        unless ← isDefEq t (← inferType src) do
          throwError "transportContext: no source for {G}"
        g'.assign src
    for g' in gs do
      if (← g'.isAssigned) then continue
      let (_, g3) ← g'.intro1P
      let (h, g4) ← g3.intro1P
      transportContext L conv notCovered special g4 (mkFVar h)
    return
  let env ← getEnv
  if isStructure env n then
    -- Build the constructor application field by field, so each field's
    -- goal is matched with its projection from `src`.
    let ctor := getStructureCtor env n
    let .const _ us := Gw.getAppFn | unreachable!
    let mut e := mkAppN (mkConst ctor.name us) Gw.getAppArgs
    for f in getStructureFields env n do
      let ety ← whnf (← inferType e)
      let .forallE _ A _ _ := ety | throwError "transportContext: constructor type {ety}"
      let m ← mkFreshExprSyntheticOpaqueMVar A
      if let some k := special (n ++ f) then
        setGoals [m.mvarId!]; k
      else
        transportContext L conv notCovered special m.mvarId! (← mkProjection src f)
      e := mkApp e m
    g.assign e
    return
  throwError "transportContext: unhandled goal {G}"

/-- Closes the goal from a hypothesis `U T = X` (or `X = U T`), where `U` is
`L`'s underlying-type function, when Perennial's instances give
`IsUnderlying T u` in `L` or `L'` with `u` built from a different constructor
than `X`. -/
def underlyingClash (L L' : Lean.Expr) : TacticM Unit := withMainContext do
  let UL ← mkAppM ``GoTypeFns.underlying #[← mkAppOptM ``GoLocalContext.typeFns #[none, some L]]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (_, lhs, rhs) := ty.eq? | continue
    for (side, flip) in [(lhs, false), (rhs, true)] do
      unless side.isApp do continue
      let T := side.appArg!
      unless ← isDefEq side (mkApp UL T) do continue
      for lc in [L', L] do
        try
          let u ← mkFreshExprMVar (mkConst ``go.GoType)
          let inst ← synthInstance
            (← mkAppOptM ``go.IsUnderlying #[none, some lc, some T, some u])
          let u ← instantiateMVars u
          let hu ← mkAppOptM ``go.IsUnderlying.is_underlying
            #[none, some lc, some T, some u, some inst]
          let hd ← if flip then mkEqSymm d.toExpr else pure d.toExpr
          let hx ← mkEqTrans (← mkEqSymm hu) hd
          let g ← (← getMainGoal).assert `hx (← inferType hx) hx
          let (fv, g) ← g.intro1P
          unless (← g.cases fv).isEmpty do throwError "underlyingClash: goals remain"
          setGoals []
          return
        catch _ => pure ()
  throwError "underlyingClash: no contradiction found"

/-- Adds, for each local `IsUnderlying`, `UnderlyingEq` or
`UnderlyingDirectedEq` hypothesis, its equation stated with `L`'s
underlying-type function. -/
def addUnderlyingEqs (L : Lean.Expr) : TacticM Unit := withMainContext do
  let UL ← mkAppM ``GoTypeFns.underlying #[← mkAppOptM ``GoLocalContext.typeFns #[none, some L]]
  let mut g ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some n := ty.getAppFn.constName? | continue
    unless [``go.IsUnderlying, ``go.UnderlyingEq, ``go.UnderlyingDirectedEq].contains n do
      continue
    let pf ← mkProjection d.toExpr (getStructureFields (← getEnv) n)[0]!
    let args := ty.getAppArgs
    let pty ← if n == ``go.IsUnderlying then mkEq (mkApp UL args[2]!) args[3]!
      else mkEq (mkApp UL args[2]!) (mkApp UL args[3]!)
    g ← g.assert `ueq pty (← mkExpectedTypeHint pf pty)
    let (_, g') ← g.intro1P
    g := g'
  replaceMainGoal [g]

/-- `shrincs_underlying_eqs L` runs `addUnderlyingEqs L`. -/
elab "shrincs_underlying_eqs " L:term : tactic => do
  addUnderlyingEqs (← Term.elabTerm L none)

/-- `shrincs_underlying_clash L, L'` runs `underlyingClash L L'`. -/
elab "shrincs_underlying_clash " L:term "," L':term : tactic => do
  underlyingClash (← Term.elabTerm L none) (← Term.elabTerm L' none)

/-- Closes the goal by `cases` on a hypothesis that equates two different
constructors. -/
elab "shrincs_ctor_clash" : tactic => withMainContext do
  let g ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless (← instantiateMVars d.type).isEq do continue
    try
      if (← g.cases d.fvarId).isEmpty then
        replaceMainGoal []
        return
    catch _ => pure ()
  throwError "shrincs_ctor_clash: no contradiction found"

/-- `shrincs_not_covered L, L'` proves `NotCovered L conv i a` for a rule of
`go.Semantics`: it takes each kind of added step apart and refutes it from
the instruction, the argument's literal shape, and the underlying types that
the hypotheses and Perennial's instances fix. It fails if any case is left. -/
syntax "shrincs_not_covered " term "," term : tactic
macro_rules
  | `(tactic| shrincs_not_covered $L, $L') => `(tactic|
      (shrincs_underlying_eqs $L
       (try simp only [Perennial.underlying] at *)
       rintro ⟨e, hc⟩
       cases hc <;> (try simp_all) <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;>
         (try simp_all) <;> first | shrincs_underlying_clash $L, $L' | shrincs_ctor_clash))

/-- `shrincs_transport L, conv, hU, src` closes a goal stated in
`extend L conv` with `src`, the same statement in `L`, by
`transportContext`. The three lift rules of `go.CoreSemantics` are closed by
their `_extend` theorems with the idempotence proof `hU`. -/
elab "shrincs_transport " L:term "," conv:term "," hU:term "," src:term : tactic => do
  let g ← getMainGoal
  let L ← Term.elabTerm L none
  let conv ← Term.elabTerm conv none
  let src ← Term.elabTerm src none
  Term.synthesizeSyntheticMVarsNoPostponing
  let Lt ← Term.exprToSyntax L
  let L't ← Term.exprToSyntax (← mkAppM ``extend #[L, conv])
  let ct ← Term.exprToSyntax conv
  let special : Name → Option (TacticM Unit) := fun f =>
    if f == ``go.CoreSemantics.slice_underlying then
      some (do evalTactic (← `(tactic| exact slice_underlying_extend $Lt $ct $hU)))
    else if f == ``go.CoreSemantics.go_op_underlying then
      some (do evalTactic (← `(tactic| exact go_op_underlying_extend $Lt $ct $hU)))
    else if f == ``go.CoreSemantics.convert_underlying then
      some (do evalTactic (← `(tactic| exact convert_underlying_extend $Lt $ct $hU)))
    else none
  transportContext L conv (do evalTactic (← `(tactic| shrincs_not_covered $Lt, $L't)))
    special g src

section extend
variable [GooseExts] [GoGlobalContext]

set_option maxHeartbeats 1000000 in
-- The transport elaborates one proof per field of `go.Semantics`, several
-- hundred in all, which needs more than the default heartbeat budget.
/-- **`go.Semantics` holds in the extended context.** If the local context
`L` satisfies `go.Semantics` and its underlying-type function is idempotent,
then `extend L conv` satisfies `go.Semantics`. -/
@[instance_reducible] noncomputable def semanticsExtend [L : GoLocalContext] (conv : GoSlice → Expr)
    [sem : go.Semantics] (hU : UnderlyingIdempotent L) : @go.Semantics _ (extend L conv) _ := by
  have hne := intoVal_w64_ne_w32 (sem := sem)
  shrincs_transport L, conv, hU, sem

end extend

end SemanticsModel
end ShrincsGo
end Perennial
