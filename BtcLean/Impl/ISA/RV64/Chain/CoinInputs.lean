import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinAddAll

/-!
  # The constants for btcd's functions that change the coins on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The constants of the binary. -/
structure CoinInputs (G : Program) (S : Given) : Prop where
  /-- The records of the opcodes. -/
  table : OpcodeRecords G S
  /-- The type `UtxoEntry`. -/
  entry : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType
  /-- The type `SpentTxOut`. -/
  spent : Constant S btcdRV64SpentOutTypeBase btcdRV64SpentOutType
  /-- The type `wire.OutPoint`. -/
  outPoint : Constant S btcdRV64OutPointTypeBase btcdRV64OutPointType
  /-- The limits of the consensus rules and the zero hash. -/
  gl : Globals G S
  /-- Other types. -/
  types : BtcdTypes S
  /-- The types of the functions that hash. -/
  types' : MerkleTypes S

end BtcLean.Impl.ISA.RV64.Chain
