import BtcLean.Impl.ISA.X86.Chain.BtcdHeaderContext
import BtcLean.Impl.ISA.X86.Chain.HeightLibs
import BtcLean.Impl.ISA.X86.Chain.WitnessLibs

/-!
  # What btcd's checkBlockContext needs on x86-64

  The function needs all that the checks of the header, of the coinbase height and of the
  witness commitment need.

  Checked claims:
  * `BlockContextLibs.height`: the part for the check of the coinbase height.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.RV64.Go (Given)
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

variable {G : Program} {S : Given}

/-- The part for the check of the coinbase height. -/
theorem BlockContextLibs.height (libs : BlockContextLibs G S) : HeightLibs G S where
  rt := libs.witness.rt
  lib := libs.witness.lib
  msg := libs.witness.msg
  gl := libs.witness.gl
  types := libs.witness.types'
  builder := libs.builder

end BtcLean.Impl.ISA.X86.Chain
