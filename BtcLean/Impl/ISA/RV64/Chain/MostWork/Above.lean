import BtcLean.Impl.ISA.RV64.Chain.MostWork.Usable

/-!
  # The path from a candidate down to a block

  Checked claims:
  * `Above.rec_on`: a claim holds for a path if it holds at the end and survives one more entry.
  * `Above.unusable`: a candidate above a block that is not usable is not usable either.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The path down from the entry `e` to the entry `z`. All entries above `z` have the property
`P`. -/
def Above (E : BlockTree) (P : Word → Prop) (z e : Word) : Prop :=
  Relation.ReflTransGen (fun a b => P a ∧ E.prev a = b) e z

variable {E : BlockTree} {active : List Word} {s : Word → Word} {P Q : Word → Prop} {e z : Word}

/-- The end of the path. -/
theorem Above.here : Above E P z z := .refl

/-- One more entry. -/
theorem Above.step (one : P e) (rest : Above E P z (E.prev e)) : Above E P z e :=
  .head ⟨one, rfl⟩ rest

/-- The start of a path is the end, or it has the property. -/
theorem Above.split (h : Above E P z e) : e = z ∨ P e ∧ Above E P z (E.prev e) := by
  rcases h.cases_head with same | ⟨_, ⟨one, rfl⟩, rest⟩
  · exact .inl same
  · exact .inr ⟨one, rest⟩

/-- A claim holds for a path if it holds at the end and survives one more entry. -/
@[elab_as_elim]
theorem Above.rec_on {C : Word → Prop} (h : Above E P z e) (here : C z)
    (step : ∀ e, P e → Above E P z (E.prev e) → C (E.prev e) → C e) : C e := by
  refine Relation.ReflTransGen.head_induction_on h here ?_
  rintro a _ ⟨one, rfl⟩ rest claim
  exact step a one rest claim

/-- The entries of a path may have a weaker property. -/
theorem Above.imp (h : Above E P z e) (k : ∀ e, P e → Q e) : Above E Q z e :=
  h.rec_on .here fun e one _ rest => .step (k e one) rest

/-- A candidate above a block that is not usable is not usable either. -/
theorem Above.unusable (h : Above E P z e) (bad : ¬Usable E active s z)
    (off : ∀ e, P e → e ≠ 0#64 ∧ ¬E.Joined active e) : ¬Usable E active s e :=
  h.rec_on bad fun e one _ low usable =>
    low (usable.sound (off e one).1 (off e one).2).2

end BtcLean.Impl.ISA.RV64.Chain
