import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # Joining the parts of a function on x86-64

  A long function is proved in parts. The end of one part is the start of the
  next. It is an address together with a claim about the registers and the
  memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

variable {p : Permissions} {lib : Library} {u : Nat → Word} {g : Flags} {heap : Memory}
  {fs : Word}

/-- The run is at `pc` with these registers and this memory. -/
def Reached (pc fs : Word) (hold : (Nat → Word) → Memory → Prop) (t : State) : Prop :=
  t.pc = pc ∧ t.fsBase = fs ∧ hold t.regs t.mem

/-- A run that is already there. -/
theorem reached {pc : Word} {hold : (Nat → Word) → Memory → Prop} (h : hold u heap) :
    Leads p lib ⟨pc, u, g, heap, fs⟩ (Reached pc fs hold) := .done ⟨rfl, rfl, h⟩

end BtcLean.Impl.ISA.X86.Chain
