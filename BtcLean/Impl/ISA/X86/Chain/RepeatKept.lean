import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The stack frame of btcd's checkBIP0030 on x86-64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function keeps on its stack and in its arguments. -/
structure RepeatKept (u : Nat → Word) (p c : Word) (m : Memory) : Prop where
  /-- The BlockChain. -/
  chain : readLE m (u 4 + 8#64) 8 = u 0
  /-- The view. -/
  view : readLE m (u 4 + 32#64) 8 = u 7
  /-- The map of the view. -/
  map : readLE m (u 7) 8 = p
  /-- The coin cache. -/
  cache : readLE m (u 0 + 184#64) 8 = c

end BtcLean.Impl.ISA.X86.Chain
