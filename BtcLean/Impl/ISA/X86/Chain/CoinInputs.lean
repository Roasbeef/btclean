import BtcLean.Impl.ISA.X86.Chain.BtcdCoinAddAll
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.X86.Chain.Go.ErrorLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.HashLibrary

/-!
  # The constants for btcd's functions on coins on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.RV64.Go (Constant Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The constants of the binary. -/
structure CoinInputs (G : Program) (S : Given) : Prop where
  /-- The records of the opcodes. -/
  table : OpcodeRecords G S
  /-- The type `UtxoEntry`. -/
  entry : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType
  /-- The type `SpentTxOut`. -/
  spent : Constant S btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType
  /-- The type `wire.OutPoint`. -/
  outPoint : Constant S btcdAMD64OutPointTypeBase btcdAMD64OutPointType
  /-- The limits of the consensus rules and the zero hash. -/
  gl : Globals G S
  /-- Other types. -/
  types : BtcdTypes S
  /-- The types of the functions that hash. -/
  types' : MerkleTypes S

end BtcLean.Impl.ISA.X86.Chain
