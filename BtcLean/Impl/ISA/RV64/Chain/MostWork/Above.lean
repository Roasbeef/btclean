import BtcLean.Impl.ISA.RV64.Chain.MostWork.Usable

/-!
  # The path from a candidate down to a block

  Checked claims:
  * `Above.unusable`: a candidate above a block that is not usable is not usable either.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The path down from an entry to the entry `z`. All entries above `z` have the property `P`. -/
inductive Above (E : BlockTree) (P : Word → Prop) (z : Word) : Word → Prop
  /-- The end of the path. -/
  | here : Above E P z z
  /-- One more entry. -/
  | step {e : Word} : P e → Above E P z (E.prev e) → Above E P z e

variable {E : BlockTree} {active : List Word} {s : Word → Word} {P Q : Word → Prop} {e z : Word}

/-- The entries of a path may have a weaker property. -/
theorem Above.imp (h : Above E P z e) (k : ∀ e, P e → Q e) : Above E Q z e := by
  induction h with
  | here => exact .here
  | step one _ ih => exact .step (k _ one) ih

/-- A candidate above a block that is not usable is not usable either. -/
theorem Above.unusable (h : Above E P z e) (bad : ¬Usable E active s z)
    (off : ∀ e, P e → e ≠ 0#64 ∧ ¬E.Joined active e) : ¬Usable E active s e := by
  induction h with
  | here => exact bad
  | step one _ ih => exact fun usable => ih (usable.sound (off _ one).1 (off _ one).2).2

end BtcLean.Impl.ISA.RV64.Chain
