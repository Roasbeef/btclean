import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # Joining the parts of a function

  A long function is proved in parts. The end of one part is the start of the
  next. It is an address together with a claim about the registers and the
  memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open Wide

variable {p : Permissions} {lib : Library} {u : Nat → Word} {heap : Memory}

/-- The run is at `pc` with these registers and this memory. -/
def Reached (pc : Word) (hold : (Nat → Word) → Memory → Prop) (t : State) : Prop :=
  t.pc = pc ∧ hold t.regs t.mem

/-- A run that is already there. -/
theorem reached {pc : Word} {hold : (Nat → Word) → Memory → Prop} (h : hold u heap) :
    Leads p lib ⟨pc, u, heap⟩ (Reached pc hold) := .done ⟨rfl, h⟩

/-- Two steps keep the registers. -/
theorem keeps_after {l : List Nat} {v w : Nat → Word} (h : Keeps l w v) (k : Keeps l v u) :
    Keeps l w u := fun j mem => (h j mem).trans (k j mem)

end BtcLean.Impl.ISA.RV64.Chain
