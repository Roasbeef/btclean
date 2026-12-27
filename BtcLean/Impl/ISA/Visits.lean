import BtcLean.Impl.ISA.Served

/-!
  # The states that a run goes through

  `Served` speaks about the last state of a run. Some conclusions need an
  earlier state, for example the arguments of a call that the run made. A run
  visits the states after each checked step and after each reply of a library
  function.

  Checked claims:
  * `Served.visits`: a run visits the state in which it stops.
  * `Visits.path`: it visits each state on a path of its code.
-/

namespace BtcLean.Impl.ISA

open Relation (ReflTransGen)

/-- One checked step, or one call with the reply of the library. -/
def Move {σ : Type} (step : σ → σ → Prop) (lib : Library σ) (s t : σ) : Prop :=
  step s t ∨ (lib.ready s ∧ lib.reply s t)

/-- A run from `s` can go through `t`. -/
def Visits {σ : Type} (step : σ → σ → Prop) (lib : Library σ) : σ → σ → Prop :=
  ReflTransGen (Move step lib)

variable {σ : Type} {step : σ → σ → Prop} {lib : Library σ} {post : σ → Prop} {s t : σ}

/-- A run visits each state on a path of its code. -/
theorem Visits.path (path : ReflTransGen step s t) : Visits step lib s t :=
  path.lift id fun _ _ one => .inl one

/-- A run visits the state in which it stops. -/
theorem Served.visits (run : Served step lib post s) :
    Served step lib (fun t => post t ∧ Visits step lib s t) s := by
  refine run (fun s => Served step lib (fun t => post t ∧ Visits step lib s t) s)
    (fun s done => .done ⟨done, .refl⟩) ?_ ?_
  · intro s t path next
    exact .code path (next.mono fun u done => ⟨done.1, (Visits.path path).trans done.2⟩)
  · intro s ready some next
    exact .call ready some fun t reply =>
      (next t reply).mono fun u done => ⟨done.1, .head (.inr ⟨ready, reply⟩) done.2⟩

end BtcLean.Impl.ISA
