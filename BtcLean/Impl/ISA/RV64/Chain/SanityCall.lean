import BtcLean.Impl.ISA.RV64.Chain.Go.Activation
import BtcLean.Impl.ISA.RV64.Chain.Go.Program
import BtcLean.Transaction.Tx

/-!
  # A run of btcd's checkBlockSanity

  The parts of the proof about `checkBlockSanity` share these names.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- One run of checkBlockSanity. -/
structure SanityCall where
  /-- The call. -/
  A : Activation
  /-- The registers at its start. -/
  r : Nat → Word
  /-- The stack pointer of the function. -/
  sp : Word
  /-- The structures btcutil.Tx. -/
  bs : List Word
  /-- Their transactions. -/
  txs : List Tx
  /-- The objects with cached values before the call. -/
  hs : List (Word × Nat)

end BtcLean.Impl.ISA.RV64.Chain
