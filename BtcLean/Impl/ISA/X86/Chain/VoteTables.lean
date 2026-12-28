import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime

/-!
  # The constants for btcd's soft fork state on x86-64

  The code asks about a soft fork through three interfaces. The tables of their methods
  are constants of the binary, like the types of new objects.

  Checked claims:
  * `VoteTables.more`: they are still there when a part of the run has more inputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Table Constant Extends)
open Go

/-- The constants are in memory. -/
structure VoteTables (G : Program) (S : Given) : Prop where
  /-- The type `wire.BlockHeader`. -/
  header : Table G.base S btcdAMD64NodeHeaderTypeBase btcdAMD64NodeHeaderType
  /-- The type `blockchain.deploymentChecker`. -/
  asked : Constant S btcdAMD64CheckerTypeBase btcdAMD64CheckerType
  /-- The methods of `*blockchain.deploymentChecker` as a `thresholdConditionChecker`. -/
  checker : Table G.base S btcdAMD64CheckerTableBase btcdAMD64CheckerTable
  /-- The methods of `*chaincfg.MedianTimeDeploymentStarter`. -/
  starter : Table G.base S btcdAMD64StarterTableBase btcdAMD64StarterTable
  /-- The methods of `*chaincfg.MedianTimeDeploymentEnder`. -/
  ender : Table G.base S btcdAMD64EnderTableBase btcdAMD64EnderTable
  /-- The methods of `*blockchain.BlockChain` as a `BlockClock`. -/
  clock : Table G.base S btcdAMD64ClockTableBase btcdAMD64ClockTable

variable {G : Program} {S S' : Given}

/-- More inputs keep the constants. -/
theorem VoteTables.more (h : VoteTables G S) (e : Extends S S') : VoteTables G S' where
  header := e.table h.header
  asked := e.constant h.asked
  checker := e.table h.checker
  starter := e.table h.starter
  ender := e.table h.ender
  clock := e.table h.clock

end BtcLean.Impl.ISA.X86.Chain
