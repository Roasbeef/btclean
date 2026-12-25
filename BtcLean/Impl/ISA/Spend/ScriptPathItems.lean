import BtcLean.Script.Spend.WitnessProgram

/-!
  # The items of a Taproot script path

  Checked claims:
  * The control block and the script are the last two items that the rule of
    Script leaves after it removes the annex.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script.Taproot (stripAnnex)

variable {witness inputs : List (List UInt8)} {control script : List UInt8}

/-- The places of the control block and of the script in the witness. -/
theorem split_items (split : (stripAnnex witness).reverse = control :: script :: inputs) :
    2 ≤ (stripAnnex witness).length ∧ (stripAnnex witness).length ≤ witness.length ∧
      witness[(stripAnnex witness).length - 1]? = some control ∧
      witness[(stripAnnex witness).length - 2]? = some script := by
  have parts : stripAnnex witness = inputs.reverse ++ [script, control] := by
    have h := congrArg List.reverse split
    simpa using h
  have before : ∃ rest, witness = stripAnnex witness ++ rest := by
    unfold stripAnnex
    split
    · rcases List.eq_nil_or_concat witness with rfl | ⟨init, last, rfl⟩
      · exact ⟨[], rfl⟩
      · exact ⟨[last], by simp⟩
    · exact ⟨[], by simp⟩
  obtain ⟨rest, whole⟩ := before
  generalize stripAnnex witness = kept at parts whole
  subst whole parts
  exact ⟨by simp, by simp, by simp, by simp⟩

end BtcLean.Impl.ISA.Spend
