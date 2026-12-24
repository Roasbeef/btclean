import BtcLean.Impl.ISA.Served

/-!
  # One library that meets several contracts

  A routine calls functions of several kinds, and each kind has its own
  contract. A proof does not fix the whole library. It asks only that
  the library in use covers the contracts that it needs.

  Checked claims:
  * A run under one contract is a run under any library that covers it.
-/

namespace BtcLean.Impl.ISA

variable {σ : Type} {step : σ → σ → Prop} {part lib : Library σ} {post : σ → Prop} {s : σ}

/-- Every call admitted by `part` is admitted and answered by `lib`, and
each answer is one that `part` allows. -/
def Library.Covers (lib part : Library σ) : Prop :=
  ∀ s, part.ready s → lib.ready s ∧ (∃ t, lib.reply s t) ∧ ∀ t, lib.reply s t → part.reply s t

/-- A contract whose admitted calls all have an answer covers itself. -/
theorem Library.Covers.refl (live : ∀ s, lib.ready s → ∃ t, lib.reply s t) : lib.Covers lib :=
  fun s ready => ⟨ready, live s ready, fun _ reply => reply⟩

/-- A run carries over to a library that covers its contract. -/
theorem Served.widen (h : Served step part post s) (cover : lib.Covers part) :
    Served step lib post s := by
  refine h (Served step lib post) (fun _ done => .done done) (fun _ _ path => .code path) ?_
  intro u ready _ next
  obtain ⟨admitted, answer, allowed⟩ := cover u ready
  exact .call admitted answer fun t reply => next t (allowed t reply)

/-- A covered call continues from every reply that its contract allows. -/
theorem Served.cover (cover : lib.Covers part) (ready : part.ready s)
    (h : ∀ t, part.reply s t → Served step lib post t) : Served step lib post s :=
  have call := cover s ready
  .call call.1 call.2.1 fun t reply => h t (call.2.2 t reply)

end BtcLean.Impl.ISA
