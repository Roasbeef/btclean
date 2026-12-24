import BtcLean.Impl.ISA.LibraryCovers

/-!
  # Two service contracts as one library

  Checked claims:
  * If no entry state is admitted by both contracts, the joined library
    covers each of them.
-/

namespace BtcLean.Impl.ISA

variable {σ : Type} {left right part : Library σ}

/-- The library that answers the calls of both contracts. -/
def Library.join (left right : Library σ) : Library σ where
  ready s := left.ready s ∨ right.ready s
  reply s t := (left.ready s → left.reply s t) ∧ (right.ready s → right.reply s t)

/-- The joined library covers what its first part covers. -/
theorem Library.join_left (cover : left.Covers part)
    (apart : ∀ s, part.ready s → ¬right.ready s) : (left.join right).Covers part := by
  intro s ready
  obtain ⟨admitted, ⟨t, reply⟩, allowed⟩ := cover s ready
  exact ⟨.inl admitted, ⟨t, fun _ => reply, fun other => absurd other (apart s ready)⟩,
    fun t both => allowed t (both.1 admitted)⟩

/-- The joined library covers what its second part covers. -/
theorem Library.join_right (cover : right.Covers part)
    (apart : ∀ s, part.ready s → ¬left.ready s) : (left.join right).Covers part := by
  intro s ready
  obtain ⟨admitted, ⟨t, reply⟩, allowed⟩ := cover s ready
  exact ⟨.inr admitted, ⟨t, fun other => absurd other (apart s ready), fun _ => reply⟩,
    fun t both => allowed t (both.2 admitted)⟩

end BtcLean.Impl.ISA
