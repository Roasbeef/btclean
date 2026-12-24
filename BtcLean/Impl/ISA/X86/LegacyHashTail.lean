import BtcLean.Impl.ISA.X86.LegacyHashSteps

/-!
  # The state after the outputs of a legacy hash on x86-64

  The registers of the loops are no longer needed.

  Checked claims:
  * The context and the transaction are still live.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open WitnessHash
open Core.Sha (Buffered)

/-- The state after the inputs, with the message so far. The script is no
longer needed. -/
structure Tail (sp fs : Word) (base : Memory) (tx : Word) (bytes : List UInt8) (off : Word)
    (t : State) : Prop where
  /-- Control and the changes since the loops started. -/
  point : Point sp fs base (spots sp hot) t.regs off t
  /-- The hash context. -/
  hash : t.regs 13 = sp + mainAt
  /-- The transaction. -/
  tx : t.regs 15 = tx
  /-- The message so far. -/
  data : Buffered t.mem (sp + mainAt) bytes

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
