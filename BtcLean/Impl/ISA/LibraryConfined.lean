import BtcLean.Impl.ISA.LibraryJoin

/-!
  # Replies that keep a relation

  A library may allow replies that change more than its caller could change.
  For a proof about a concrete library it is enough that every call also has a
  reply without such changes.

  Checked claims:
  * The join of two such libraries is one, if a reply of the first is a reply
    of the second for every call that both admit.
-/

namespace BtcLean.Impl.ISA

variable {σ : Type} {lib left right : Library σ} {keep : σ → σ → Prop}

/-- Every admitted call has a reply that is related to its entry. -/
def Library.Confined (lib : Library σ) (keep : σ → σ → Prop) : Prop :=
  ∀ s, lib.ready s → ∃ t, lib.reply s t ∧ keep s t

/-- Every reply is related to its entry. -/
theorem Library.Confined.of_all (live : ∀ s, lib.ready s → ∃ t, lib.reply s t)
    (all : ∀ s t, lib.ready s → lib.reply s t → keep s t) : lib.Confined keep := fun s ready =>
  (live s ready).imp fun t reply => ⟨reply, all s t ready reply⟩

/-- Two contracts as one library. -/
theorem Library.Confined.join (one : left.Confined keep) (two : right.Confined keep)
    (both : ∀ s t, left.ready s → right.ready s → left.reply s t → right.reply s t) :
    (left.join right).Confined keep := by
  intro s ready
  by_cases first : left.ready s
  · obtain ⟨t, reply, kept⟩ := one s first
    exact ⟨t, ⟨fun _ => reply, fun second => both s t first second reply⟩, kept⟩
  · obtain ⟨t, reply, kept⟩ := two s (ready.resolve_left first)
    exact ⟨t, ⟨fun other => absurd other first, fun _ => reply⟩, kept⟩

end BtcLean.Impl.ISA
