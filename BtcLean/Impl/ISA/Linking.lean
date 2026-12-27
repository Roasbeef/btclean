import BtcLean.Impl.ISA.Visits

/-!
  # Replacing contracts by the code behind them

  A run may call a function through a contract. If the machine code of that
  function meets the contract, the code can take the place of the call. The
  code may need more permissions than its caller and may call other functions.

  The caller may also not see all of a state, for example the private data of
  the function. The run of the caller is then a run of views of the states. An
  invariant says what the whole state keeps between two calls.

  Checked claims:
  * `Served.link`: a run with contracts on views is a run on the states with
    the code behind the contracts.
-/

namespace BtcLean.Impl.ISA

open Relation (ReflTransGen)

variable {σ : Type} {step wide : σ → σ → Prop} {lib low : Library σ} {view : σ → σ}
  {post keep : σ → Prop} {s t : σ}

/-- A path of views is the view of a path. -/
private theorem path_keeps
    (steps : ∀ s t, step (view s) t → keep s → ∃ u, wide s u ∧ view u = t ∧ keep u)
    (path : ReflTransGen step (view s) t) (now : keep s) :
    ∃ u, ReflTransGen wide s u ∧ view u = t ∧ keep u := by
  induction path with
  | refl => exact ⟨s, .refl, rfl, now⟩
  | tail _ last ih =>
    obtain ⟨u, path, rfl, kept⟩ := ih
    obtain ⟨v, one, seen, kept⟩ := steps u _ last kept
    exact ⟨v, path.tail one, seen, kept⟩

/-- Code that answers every call of a library as its contract says takes the
place of the library. -/
theorem Served.link (run : Served step lib post (view s))
    (steps : ∀ s t, step (view s) t → keep s → ∃ u, wide s u ∧ view u = t ∧ keep u)
    (calls : ∀ s, lib.ready (view s) → keep s →
      Served wide low (fun t => lib.reply (view s) (view t) ∧ keep t) s)
    (now : keep s) : Served wide low (fun t => post (view t) ∧ keep t) s := by
  refine run (fun v => ∀ s, view s = v → keep s →
    Served wide low (fun t => post (view t) ∧ keep t) s) ?_ ?_ ?_ s rfl now
  · rintro v done s rfl now
    exact .done ⟨done, now⟩
  · rintro v t path next s rfl now
    obtain ⟨u, path, seen, kept⟩ := path_keeps steps path now
    exact .code path (next u seen kept)
  · rintro v ready _ next s rfl now
    exact (calls s ready now).bind fun t done => next (view t) done.1 t rfl done.2

end BtcLean.Impl.ISA
