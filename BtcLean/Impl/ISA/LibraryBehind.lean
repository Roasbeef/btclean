import BtcLean.Impl.ISA.LibraryConfined
import BtcLean.Impl.ISA.LibraryCovers

/-!
  # A library behind a view of the state

  The caller of a routine may see less than the routine. Then the outside
  functions of the caller have contracts about the view, and the functions of
  the routine have contracts about the whole state. This module joins both.

  Checked claims:
  * The joined library answers each call of the caller with a reply that the
    caller's contract allows for the view.
  * It covers what the library of the routine covers.
-/

namespace BtcLean.Impl.ISA

variable {σ : Type} {outer inner part : Library σ} {view : σ → σ} {keep : σ → σ → Prop}

/-- The library that answers the calls of `outer` on the view and the calls of
`inner` on the whole state. -/
def Library.behind (outer inner : Library σ) (view : σ → σ) (keep : σ → σ → Prop) :
    Library σ where
  ready s := outer.ready (view s) ∨ inner.ready s
  reply s t := (outer.ready (view s) → outer.reply (view s) (view t) ∧ keep s t) ∧
    (inner.ready s → inner.reply s t)

/-- Each call of the caller has a reply, and each reply is one that the caller
allows. -/
theorem Library.behind_outer
    (live : ∀ s, outer.ready (view s) → ∃ t, outer.reply (view s) (view t) ∧ keep s t)
    (agree : ∀ s t, outer.ready (view s) → inner.ready s → outer.reply (view s) (view t) →
      keep s t → inner.reply s t) (s : σ) (ready : outer.ready (view s)) :
    (outer.behind inner view keep).ready s ∧ (∃ t, (outer.behind inner view keep).reply s t) ∧
      ∀ t, (outer.behind inner view keep).reply s t → outer.reply (view s) (view t) ∧ keep s t := by
  obtain ⟨t, reply, kept⟩ := live s ready
  exact ⟨.inl ready, ⟨t, fun _ => ⟨reply, kept⟩, fun own => agree s t ready own reply kept⟩,
    fun _ both => both.1 ready⟩

/-- The calls of the routine are answered too. -/
theorem Library.behind_inner
    (live : ∀ s, outer.ready (view s) → ∃ t, outer.reply (view s) (view t) ∧ keep s t)
    (agree : ∀ s t, outer.ready (view s) → inner.ready s → outer.reply (view s) (view t) →
      keep s t → inner.reply s t) (cover : inner.Covers part) :
    (outer.behind inner view keep).Covers part := by
  intro s ready
  obtain ⟨admitted, ⟨t, reply⟩, allowed⟩ := cover s ready
  refine ⟨.inr admitted, ?_, fun t both => allowed t (both.2 admitted)⟩
  by_cases first : outer.ready (view s)
  · exact (Library.behind_outer live agree s first).2.1
  · exact ⟨t, fun other => absurd other first, fun _ => reply⟩

end BtcLean.Impl.ISA
