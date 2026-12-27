import BtcLean.Impl.ISA.RV64.Limit
import BtcLean.Impl.ISA.X86.Access

/-!
  # Steps of the x86-64 machine with fewer permissions

  A proof can allow stores to only some of the writable bytes. The run then
  shows which bytes a function changes.

  Checked claims:

  * a step with fewer writable bytes is also a step with all permissions
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {part : Word → Prop} {s t : State}

private theorem span {a : Word} {n : Nat} (h : UserSpan (p.limit part).writable a n) :
    UserSpan p.writable a n :=
  ⟨h.1, fun i lt => ⟨(h.2 i lt).1, (h.2 i lt).2.1⟩⟩

private theorem operand {d : Operand} {n : Nat}
    (h : d.permitted (p.limit part).writable s n) : d.permitted p.writable s n := by
  cases d <;> first | trivial | exact span h

/-- A step with fewer permissions is a step with all permissions. -/
theorem CheckedStep.unlimited (h : CheckedStep (p.limit part) s t) : CheckedStep p s t := by
  obtain ⟨op, n, fetched, pos, code, allowed, next⟩ := h
  refine ⟨op, n, fetched, pos, code, ?_, next⟩
  cases op <;> first
    | exact allowed
    | exact span allowed
    | exact operand allowed
    | exact ⟨allowed.1, span allowed.2⟩
    | exact ⟨allowed.1, operand allowed.2⟩
    | exact ⟨allowed.1, allowed.2.1, operand allowed.2.2⟩

end BtcLean.Impl.ISA.X86
