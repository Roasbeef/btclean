import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.BlockImages.BtcdTimeRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Table

/-!
  # The constants that btcd's header checks read

  The checks get the previous block, the chain and the clock as interface
  values. The tables of their methods are constants of the binary.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.BlockImages
open Go

/-- The constants are in memory and can be read. -/
structure BtcdTables (G : Program) (S : Given) : Prop where
  /-- The methods of `*blockchain.medianTime` as a `MedianTimeSource`. -/
  medianTime : Table G S btcdRV64MedianTimeTableBase btcdRV64MedianTimeTable
  /-- The methods of `*blockchain.blockNode` as a `HeaderCtx`. -/
  blockNode : Table G S btcdRV64BlockNodeTableBase btcdRV64BlockNodeTable
  /-- The methods of `*blockchain.BlockChain` as a `ChainCtx`. -/
  chain : Table G S btcdRV64ChainTableBase btcdRV64ChainTable
  /-- The factor that divides nanoseconds by a billion. -/
  billionInverse : Table G S btcdRV64BillionInverseBase btcdRV64BillionInverse

end BtcLean.Impl.ISA.RV64.Chain
