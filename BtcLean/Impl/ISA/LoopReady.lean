import BtcLean.Impl.ISA.LoopPrimed

/-!
  # The state of btcd's loop after an opcode

  Step checks the size of the two stacks after every opcode. So all opcodes of a
  script except the first one start within the limit of the rule. The first one
  does too, except in a witness script with more than 1,000 items.

  Checked claims: this module contains only a definition.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Memory)

/-- What holds at the entry of Step when the stacks are within the limit of the rule. -/
structure Ready (j : Job) (w : Turn) (m : Memory) : Prop extends Primed j w m where
  /-- The two stacks are within the limit of the rule. -/
  small : w.st.stack.length + w.st.altStack.length ≤ 1000

end BtcLean.Impl.ISA.Loop
