import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Table
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The constants that btcd's header checks read

  The checks get the previous block, the chain and the clock as interface
  values. The tables of their methods are constants of the binary.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Table)
open Go

/-- The constants are in memory and can be read. -/
structure BtcdTables (G : Program) (S : Given) : Prop where
  /-- The methods of `*blockchain.medianTime` as a `MedianTimeSource`. -/
  medianTime : Table G.base S btcdAMD64MedianTimeTableBase btcdAMD64MedianTimeTable
  /-- The methods of `*blockchain.blockNode` as a `HeaderCtx`. -/
  blockNode : Table G.base S btcdAMD64BlockNodeTableBase btcdAMD64BlockNodeTable
  /-- The methods of `*blockchain.BlockChain` as a `ChainCtx`. -/
  chain : Table G.base S btcdAMD64ChainTableBase btcdAMD64ChainTable

end BtcLean.Impl.ISA.X86.Chain
