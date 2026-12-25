import BtcLean.Impl.ISA.HandlerBody
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.OpCheckSigPops

/-!
  # The entry of an RV64 routine on btcd's main stack
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state at the first instruction of a function that a handler calls. The
stack area above the stack pointer has 48 bytes. -/
structure Calls (G : Ground) (d : Nat) (base : Word) (s : State) : Prop where
  /-- Execution is at the entry. -/
  pc : s.pc = base
  /-- The return link is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The goroutine. -/
  thread : s.regs 27 = G.g
  /-- The stack area and the main stack. -/
  stage : Stage G ⟨s.regs 2, d, 48⟩ s.mem

end BtcLean.Impl.ISA.RV64
