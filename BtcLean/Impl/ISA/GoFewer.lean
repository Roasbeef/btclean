import BtcLean.Impl.ISA.GoFrame

/-!
  # The frame of a Go routine with fewer inputs

  A caller protects more bytes than its callee reads.

  Checked claims:
  * The facts about the frame hold for every smaller set of inputs that has the
    stack bound of the goroutine.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Span Permissions)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {start m : Memory}
  {g : Word}

/-- The facts for fewer inputs. -/
theorem GoFrame.fewer (f : GoFrame p H a g I start m) (sub : ∀ x, J x → I x)
    (guard : Span J (g + 16) 8) : GoFrame p H a g J start m :=
  { f with
    guard := ⟨f.guard.1, f.guard.2.1, guard⟩
    off := fun x mem => f.off x (sub x mem)
    same := fun x mem => f.same x (sub x mem)
    safe := fun x mem => f.safe x (sub x mem) }

end BtcLean.Impl.ISA
