import BtcLean.Impl.ISA.X86.Block
import BtcLean.Impl.ISA.BlockTactic

/-!
  # Symbolic execution of x86-64 basic blocks

  The common block tactic checks instruction slices. The simplification
  rules expose only the state effects required by the caller.
-/

namespace BtcLean.Impl.ISA.X86

open Lean Elab Tactic

/-- Compute and check a block at the current RIP, optionally stopping at
a listed join offset. -/
elab "x86_block " mapping:ident joins:num* : tactic => withMainContext do
  applyBlock mapping (joins.toList.map (·.getNat)) ``Finishes
    ``BtcLean.Impl.ISA.X86.State.mk ``finishes_block decodeBlock
  evalTactic (← `(tactic|
    simp (config := { decide := true }) only [Block.pre, requireStep, execute, source, write,
      put_apply, resize, addressOf, Flags.test, Flags.below, Flags.zero, signedValue,
      Option.map, Option.getD, Option.bind, bind, pure,
      ↓reduceIte, State.pc, State.regs, State.mem, State.fsBase, State.flags,
      BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc, BitVec.and_self,
      BitVec.xor_self, BitVec.shiftLeft_zero, true_and, and_true]))

end BtcLean.Impl.ISA.X86
