import BtcLean.Impl.ISA.RV64.WideBlock
import BtcLean.Impl.ISA.Tape.Done

/-!
  # Contracts of called RV64 functions
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory State reg)
open BtcLean.Impl.ISA.Reflect (Layout)
open BtcLean.Impl.ISA.Tape

/-- A function computes `F`. It returns to the address in register 1. The code that it needs is in
memory. -/
def Serves (p : Permissions) (lib : Library) (code : Memory → Prop) (c : Callee)
    (F : List Word → Nat → Word) : Prop :=
  ∀ u : State, u.pc = BitVec.ofNat 64 c.entry → (reg u.regs 1).toNat % 2 = 0 → code u.mem →
    c.Same (reg u.regs) →
    Layout (c.place (reg u.regs 1) (reg u.regs)) p c.shapes →
      Wide.Leads p lib u fun v => v.pc = reg u.regs 1 ∧ Wide.Frozen p u.mem v.mem ∧
        c.Done F (reg u.regs) u.mem (reg v.regs) v.mem

end BtcLean.Impl.ISA.RV64.Tape
