import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSanityRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant

/-!
  # The types that btcd's header checks allocate

  A call of `newobject` passes the address of a type descriptor. Its first word
  is the size of the object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.BlockImages
open Go

/-- The type descriptors are in memory. -/
structure BtcdTypes (S : Given) : Prop where
  /-- The type `big.Int`. -/
  bigInt : Constant S btcdRV64BigIntTypeBase btcdRV64BigIntType
  /-- The type `[1]big.Word`. -/
  word : Constant S btcdRV64WordTypeBase btcdRV64WordType
  /-- The type `big.Word`. -/
  limb : Constant S btcdRV64LimbTypeBase btcdRV64LimbType
  /-- The type `blockchain.RuleError`. -/
  ruleError : Constant S btcdRV64RuleErrorTypeBase btcdRV64RuleErrorType
  /-- The type `chainhash.Hash`. -/
  hash : Constant S btcdRV64HashTypeBase btcdRV64HashType
  /-- The type `time.Time`. -/
  time : Constant S btcdRV64TimeTypeBase btcdRV64TimeType
  /-- The type `int64`. -/
  int64 : Constant S btcdRV64Int64TypeBase btcdRV64Int64Type
  /-- The type `blockchain.blockNode`. -/
  blockNode : Constant S btcdRV64BlockNodeTypeBase btcdRV64BlockNodeType

end BtcLean.Impl.ISA.RV64.Chain
