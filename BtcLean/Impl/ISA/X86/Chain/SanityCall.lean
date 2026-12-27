import BtcLean.Impl.ISA.RV64.Chain.Go.Activation
import BtcLean.Transaction.Tx

/-!
  # A run of btcd's checkBlockSanity on x86-64

  The parts of the proof about `checkBlockSanity` share these names.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation)

/-- One run of checkBlockSanity. -/
structure SanityCall where
  /-- The registers at the entry. -/
  u : Nat → Word
  /-- The memory at the entry. -/
  start : Memory
  /-- The ranges that the function may write. -/
  writes : List (Word × Nat)
  /-- The room on the heap that it may use. -/
  cost : Nat
  /-- The structures btcutil.Tx. -/
  bs : List Word
  /-- Their transactions. -/
  txs : List Tx
  /-- The objects with cached values before the call. -/
  hs : List (Word × Nat)

/-- The call in the form of the modules for the heap and the stack. -/
abbrev SanityCall.A (c : SanityCall) : Activation := ⟨c.u 4, c.writes, c.cost, c.start⟩

end BtcLean.Impl.ISA.X86.Chain
