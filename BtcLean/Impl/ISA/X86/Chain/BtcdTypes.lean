import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant

/-!
  # The types that btcd's header checks allocate

  A call of `newobject` passes the address of a type descriptor. Its first word
  is the size of the object.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Constant Given)

/-- The type descriptors are in memory. -/
structure BtcdTypes (S : Given) : Prop where
  /-- The type `big.Int`. -/
  bigInt : Constant S btcdAMD64BigIntTypeBase btcdAMD64BigIntType
  /-- The type `[1]big.Word`. -/
  word : Constant S btcdAMD64WordTypeBase btcdAMD64WordType
  /-- The type `big.Word`. -/
  limb : Constant S btcdAMD64LimbTypeBase btcdAMD64LimbType
  /-- The type `blockchain.RuleError`. -/
  ruleError : Constant S btcdAMD64RuleErrorTypeBase btcdAMD64RuleErrorType
  /-- The type `chainhash.Hash`. -/
  hash : Constant S btcdAMD64HashTypeBase btcdAMD64HashType
  /-- The type `time.Time`. -/
  time : Constant S btcdAMD64TimeTypeBase btcdAMD64TimeType
  /-- The type `int64`. -/
  int64 : Constant S btcdAMD64Int64TypeBase btcdAMD64Int64Type
  /-- The type `blockchain.blockNode`. -/
  blockNode : Constant S btcdAMD64BlockNodeTypeBase btcdAMD64BlockNodeType

end BtcLean.Impl.ISA.X86.Chain
