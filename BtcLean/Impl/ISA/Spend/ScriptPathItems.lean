import BtcLean.Script.Spend.WitnessProgram

/-!
  # The items of a Taproot script path

  Checked claims:
  * The control block and the script are the last two items that the rule of
    Script leaves after it removes the annex. The inputs of the script are the
    items before them.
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

/-- The items below the script, for the items in the order of the stack. -/
theorem split_below {α : Type} {items : List α} {bytes : α → List UInt8}
    (split : (stripAnnex (items.map bytes).reverse).reverse = control :: script :: inputs) :
    ∃ front rest, items = front ++ rest ∧ rest.map bytes = inputs ∧
      (stripAnnex (items.map bytes).reverse).length - 2 = rest.length := by
  have back : ∃ front : List (List UInt8), items.map bytes = front ++ inputs := by
    unfold stripAnnex at split
    split at split
    · rw [← List.tail_reverse, List.reverse_reverse] at split
      cases eq : items.map bytes with
      | nil => simp [eq] at split
      | cons first tail =>
        rw [eq, List.tail_cons] at split
        exact ⟨[first, control, script], by rw [split]; rfl⟩
    · rw [List.reverse_reverse] at split
      exact ⟨[control, script], split⟩
  have long := congrArg List.length split
  rw [List.length_reverse] at long
  obtain ⟨front, eq⟩ := back
  obtain ⟨one, two, rfl, -, rfl⟩ := List.map_eq_append_iff.mp eq
  exact ⟨one, two, rfl, rfl, by rw [long]; simp⟩

end BtcLean.Impl.ISA.Spend
