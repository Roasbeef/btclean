import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs

/-!
  # The constants for btcd's soft fork state

  The code asks about a soft fork through three interfaces. The tables of their methods
  are constants of the binary, like the types of new objects and the small numbers that
  a log line shows.

  Checked claims:
  * `VoteTables.more`: they are still there when a part of the run has more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.BlockImages
open Go

/-- The constants are in memory. -/
structure VoteTables (G : Program) (S : Given) : Prop where
  /-- The type `wire.BlockHeader`. -/
  header : Table G S btcdRV64NodeHeaderTypeBase btcdRV64NodeHeaderType
  /-- The type `blockchain.deploymentChecker`. -/
  asked : Constant S btcdRV64CheckerTypeBase btcdRV64CheckerType
  /-- The methods of `*blockchain.deploymentChecker` as a `thresholdConditionChecker`. -/
  checker : Table G S btcdRV64CheckerTableBase btcdRV64CheckerTable
  /-- The methods of `*chaincfg.MedianTimeDeploymentStarter`. -/
  starter : Table G S btcdRV64StarterTableBase btcdRV64StarterTable
  /-- The methods of `*chaincfg.MedianTimeDeploymentEnder`. -/
  ender : Table G S btcdRV64EnderTableBase btcdRV64EnderTable
  /-- The methods of `*blockchain.BlockChain` as a `BlockClock`. -/
  clock : Table G S btcdRV64ClockTableBase btcdRV64ClockTable
  /-- The numbers below 256. -/
  numbers : Table G S btcdRV64SmallWordsBase btcdRV64SmallWords
  /-- The states `started` and `lockedIn`. -/
  early : Table G S btcdRV64EarlyStatesBase btcdRV64EarlyStates
  /-- The state `active`. -/
  active : Table G S btcdRV64ActiveCodeBase btcdRV64ActiveCode
  /-- The state `failed`. -/
  failed : Table G S btcdRV64FailedCodeBase btcdRV64FailedCode

variable {G : Program} {S S' : Given}

/-- More inputs keep the constants. -/
theorem VoteTables.more (h : VoteTables G S) (e : Extends S S') : VoteTables G S' where
  header := e.table h.header
  asked := e.constant h.asked
  checker := e.table h.checker
  starter := e.table h.starter
  ender := e.table h.ender
  clock := e.table h.clock
  numbers := e.table h.numbers
  early := e.table h.early
  active := e.table h.active
  failed := e.table h.failed

end BtcLean.Impl.ISA.RV64.Chain
