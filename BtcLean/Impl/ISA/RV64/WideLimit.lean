import BtcLean.Impl.ISA.RV64.Limit
import BtcLean.Impl.ISA.RV64.WideBlock

/-!
  # Runs of the wide RV64 machine with fewer permissions

  Checked claims:

  * a run with fewer writable bytes is also a run with all permissions
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word State)

variable {p : Permissions} {part : Word → Prop} {lib : Library} {post : State → Prop} {s t : State}

private theorem access {permit all : Word → Prop} {a : Word} {n : Nat} (sub : ∀ x, permit x → all x)
    (h : DataAccess permit a n) : DataAccess all a n :=
  ⟨h.1, h.2.1, fun i lt => sub _ (h.2.2 i lt)⟩

/-- A step with fewer permissions is a step with all permissions. -/
theorem Step.unlimited (h : Step (p.limit part) s t) : Step p s t := by
  rcases h with h | ⟨align, op, n, fetched, span, allowed, next⟩
  · exact .inl h.unlimited
  · refine .inr ⟨align, op, n, fetched, span, ?_, next⟩
    cases op <;> first
      | exact allowed
      | exact ⟨allowed.1, access (fun _ h => h.1) allowed.2⟩
      | exact ⟨allowed.1, allowed.2.1, access (fun _ h => h.1) allowed.2.2⟩
      | exact access (fun _ h => h.1) allowed

/-- A run with fewer writable bytes is also a run with all permissions. -/
theorem Leads.unlimited (h : Leads (p.limit part) lib s post) : Leads p lib s post :=
  ISA.Served.allow h fun _ _ => Step.unlimited

end BtcLean.Impl.ISA.RV64.Wide
