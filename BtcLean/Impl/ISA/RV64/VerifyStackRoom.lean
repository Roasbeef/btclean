import BtcLean.Impl.ISA.Core.SequencePoolLayout

/-!
  # The allocations around the two checked operands

  When OP_CHECKSIG runs, the interpreter owns a stack array, which can have
  more slots than the two operands use, and the buffer of the last read.
  Their sizes depend on the pushes that came before. The signature helper
  only reads the two operands, so its proofs take these sizes as a
  parameter. The P2PKH spend has four slots and a 20-byte commitment.

  Checked claims:
  * StackRoom names the sizes for one call of the helper.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Core.SequencePool (reader)

/-- The stack capacity and the reader's allocation at a signature check. -/
class StackRoom (Address : Type) where
  /-- The number of slots in the main stack's array. -/
  slots : Nat
  /-- The buffer that held the last pushed bytes. -/
  buffer : Address
  /-- The size of that buffer. -/
  size : Nat
  /-- The array has a slot for each operand. -/
  two : 2 ≤ slots
  /-- The interpreter limits the depth, and so the capacity. -/
  few : slots ≤ 2000

/-- After two pushes, DUP and the commitment, the array has four slots. -/
instance fourSlots : StackRoom (BitVec 64) := ⟨4, reader 20, 20, by decide, by decide⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
