import BtcLean.Transaction.TxOut

/-!
  # The sizes of the spent outputs in the concrete memory

  Checked claims:
  * The definition bounds the number of spent outputs and the total size of
    their locking scripts.
-/

namespace BtcLean.Impl.ISA.Core.TaprootLoader

/-- The transaction spends at most 4096 outputs with 256 KiB of locking
scripts. -/
structure SpentLimits (outs : List TxOut) : Prop where
  /-- The number of outputs. -/
  count : outs.length ≤ 4096
  /-- The size of all scripts. -/
  total : (outs.map fun x => x.scriptPubKey.code.val).flatten.length ≤ 2 ^ 18

end BtcLean.Impl.ISA.Core.TaprootLoader
