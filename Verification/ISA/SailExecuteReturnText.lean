import SailExecuteExtension

/-!
  # Sail images for the ordinary RV64 Execute return

  Keep the push images and include DropN, the final condition check,
  both stack methods and the conversion stub and entry. The conversion
  itself remains a Go runtime contract.

  Checked claims:
  * Every local decode in these images agrees with Sail.
  * The certified intervals have a gap between different images.
  * Restricting fetches retains both groups of terminal methods.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

/-- The linked methods for the push sequence and its final condition. -/
inductive ReturnImages : Word → Array (BitVec 8) → Prop where
  | prior {a code} : ExecuteImages a code → ReturnImages a code
  | drop : ReturnImages btcdRV64DropNBase btcdRV64DropN
  | jump : ReturnImages btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline
  | convert : ReturnImages btcdRV64ConvTBase btcdRV64ConvT
  | check : ReturnImages btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition
  | pop : ReturnImages btcdRV64PopBoolBase btcdRV64PopBool
  | nip : ReturnImages btcdRV64NipNBase btcdRV64NipN

/-- All images used before the last depth check remain available. -/
theorem return_extends : ExecSubset ReturnImages := fun _ _ => .prior

set_option maxHeartbeats 3000000 in
-- Kernel reduction checks every halfword in the six additional images.
/-- The complete family has certified decodes at every valid halfword. -/
theorem return_fetches {a : Word} {code : Array (BitVec 8)} (h : ReturnImages a code) :
    ∃ fuel, everyHalfword code 0 fuel = true := by
  have cert {image : Array (BitVec 8)} (yes : everyHalfword image 0 (image.size / 2) = true) :
      ∃ fuel, everyHalfword image 0 fuel = true := ⟨_, yes⟩
  cases h
  · exact execute_fetches ‹_›
  all_goals apply cert; decide +kernel

set_option maxHeartbeats 3000000 in
-- Compare every new interval to each interval of the original family.
/-- No fetch crosses between two different certified images. -/
theorem return_gap : Gapped ReturnImages := by
  intro a left b right ha hb
  cases ha <;> cases hb
  · exact execute_gap _ _ _ _ ‹_› ‹_›
  all_goals try cases ‹ExecuteImages _ _›
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr (by decide +kernel)

open Execute (DropImages CheckImages)

variable {p : Permissions} {live : Word → Prop} {old : Word} {m : Memory}

/-- The alternate stack method and conversion target are still executable. -/
theorem return_drop (h : DropImages p live old m) :
    DropImages (withinImages p ReturnImages) live old m :=
  ⟨⟨h.method.1, member_access .drop h.method.2.1, h.method.2.2⟩,
    ⟨h.jump.1, member_access .jump h.jump.2.1, h.jump.2.2⟩,
    ⟨h.convert.1, member_access .convert h.convert.2.1, h.convert.2.2⟩, h.table⟩

/-- The condition check and both stack operations are still executable. -/
theorem return_checks (h : CheckImages p live old m) :
    CheckImages (withinImages p ReturnImages) live old m :=
  ⟨⟨h.check.1, member_access .check h.check.2.1, h.check.2.2⟩,
    ⟨h.pop.1, member_access .pop h.pop.2.1, h.pop.2.2⟩,
    ⟨h.nip.1, member_access .nip h.nip.2.1, h.nip.2.2⟩⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.return_extends
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.return_fetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.return_gap
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.return_drop
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.return_checks

end BtcLean.Impl.ISA.RV64.SailCheck
