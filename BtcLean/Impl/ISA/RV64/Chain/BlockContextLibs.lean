import BtcLean.Impl.ISA.RV64.Chain.BtcdHeaderContext
import BtcLean.Impl.ISA.RV64.Chain.HeightLibs
import BtcLean.Impl.ISA.RV64.Chain.WitnessLibs

/-!
  # What btcd's checkBlockContext needs

  The function needs all that the checks of the header, of the coinbase height and of the
  witness commitment need. Its error for a block that is too heavy prints the limit.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go

/-- The libraries and the constants for `checkBlockContext`. -/
structure BlockContextLibs (G : Program) (S : Given) : Prop where
  /-- For the check of the witness commitment. -/
  witness : WitnessLibs G S
  /-- The types for the script builder. -/
  builder : BuilderTypes S
  /-- The large numbers. -/
  big : BigLibrary G
  /-- The arithmetic of large numbers. -/
  math : BigArithmetic G
  /-- The comparison of hashes. -/
  hashes : HashLibrary G
  /-- The types that the log prints. -/
  logs : LogTypes S
  /-- The method tables. -/
  tables : BtcdTables G S
  /-- The global data for headers. -/
  globals : BtcdGlobals G S
  /-- The largest weight. -/
  weight : Constant S btcdRV64WeightLimitBase btcdRV64WeightLimit
  /-- It can be read. -/
  weightShown : Shown G.p.readable 8 (btcdRV64WeightLimitBase, 8)

variable {G : Program} {S : Given}

/-- The part for the check of the coinbase height. -/
theorem BlockContextLibs.height (libs : BlockContextLibs G S) : HeightLibs G S where
  rt := libs.witness.rt
  lib := libs.witness.lib
  msg := libs.witness.msg
  gl := libs.witness.gl
  types := libs.witness.types'
  builder := libs.builder

end BtcLean.Impl.ISA.RV64.Chain
