import BtcLean.Impl.ISA.MultisigCall
import BtcLean.Impl.ISA.Spend.BodyRanges

/-!
  # The transaction of btcd's opcodeCheckMultiSig

  The engine holds a copy of the spending transaction and the index of the
  signed input.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Script (SpendContext)

/-- The context of the Script rule describes the transaction in the engine. -/
def Signs (ctx : SpendContext) (c : Call) (index : Nat) (start : Memory) : Prop :=
  ctx.tx.body = Spend.TxRead.body start (c.vm + 8) ∧ ctx.index = index ∧
    index < Spend.TxRead.count start (c.vm + 8 + 8)

end BtcLean.Impl.ISA.Multisig
