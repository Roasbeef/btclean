import BtcLean.Impl.ISA.Implemented
import BtcLean.Impl.ISA.RV64.Served

/-!
  # Runs with fewer permissions

  A proof can allow stores to only some of the writable bytes. The run then
  shows which bytes a function changes.

  Checked claims:

  * a run with fewer writable bytes is also a run with all permissions
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word State)

/-- Allow stores to only some of the writable bytes. -/
def Permissions.limit (p : Permissions) (part : Word → Prop) : Permissions where
  executable := p.executable
  readable := p.readable
  writable x := p.writable x ∧ part x
  protectedCode x code store := p.protectedCode x code store.1

variable {p : Permissions} {part : Word → Prop} {lib : Library} {post : State → Prop} {s t : State}

private theorem access {permit all : Word → Prop} {a : Word} {n : Nat} (sub : ∀ x, permit x → all x)
    (h : DataAccess permit a n) : DataAccess all a n :=
  ⟨h.1, h.2.1, fun i lt => sub _ (h.2.2 i lt)⟩

/-- A step with fewer permissions is a step with all permissions. -/
theorem CheckedStep.unlimited (h : CheckedStep (p.limit part) s t) : CheckedStep p s t := by
  obtain ⟨align, op, n, fetched, span, allowed, next⟩ := h
  refine ⟨align, op, n, fetched, span, ?_, next⟩
  cases op <;> first
    | exact allowed
    | exact access (fun _ h => h.1) allowed

/-- A run with fewer writable bytes is also a run with all permissions. -/
theorem Served.unlimited (h : Served (p.limit part) lib post s) : Served p lib post s :=
  ISA.Served.allow h fun _ _ => CheckedStep.unlimited

end BtcLean.Impl.ISA.RV64
