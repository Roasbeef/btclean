import BtcLean.Impl.ISA.Served

/-!
  # Services with proved code

  A library assumes what its services return. When the code of a service is
  part of the checked program, a proof about this code replaces the
  assumption.

  Checked claims:

  * a run with a library is a run with a smaller library that serves the calls
    of the first one
  * a run stays valid when more steps are allowed
-/

namespace BtcLean.Impl.ISA

variable {σ : Type} {step more : σ → σ → Prop} {lib inner : Library σ} {post : σ → Prop} {s : σ}

/-- Every service of the library is a run that only uses the inner library. -/
def Library.ImplementedBy (lib : Library σ) (step : σ → σ → Prop) (inner : Library σ) : Prop :=
  ∀ s, lib.ready s → Served step inner (lib.reply s) s

/-- Replace the services of a library by their code. -/
theorem Served.implement (h : Served step lib post s) (code : lib.ImplementedBy step inner) :
    Served step inner post s :=
  h (Served step inner post) (fun _ stop => .done stop) (fun _ _ path rest => .code path rest)
    fun s ready _ next => (code s ready).bind next

/-- A run stays valid when more steps are allowed. -/
theorem Served.allow (h : Served step lib post s) (sub : ∀ s t, step s t → more s t) :
    Served more lib post s :=
  h (Served more lib post) (fun _ stop => .done stop)
    (fun _ _ path rest => .code (path.lift id sub) rest)
    fun _ ready some next => .call ready some next

end BtcLean.Impl.ISA
