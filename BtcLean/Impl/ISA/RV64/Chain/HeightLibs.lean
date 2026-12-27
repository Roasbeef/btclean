import BtcLean.Impl.ISA.RV64.Chain.BuilderTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.MerkleTypes

/-!
  # What btcd's check of the coinbase height needs

  The check builds a script with the height and compares it with the script of the coinbase.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open Go

/-- The libraries and the constants for `CheckSerializedHeight`. -/
structure HeightLibs (G : Program) (S : Given) : Prop where
  /-- The runtime. -/
  rt : Runtime G
  /-- The comparison of memory. -/
  lib : BlockLibrary G
  /-- The function that makes a slice longer. -/
  msg : MessageLibrary G
  /-- The global data. -/
  gl : Globals G S
  /-- The type of a byte. -/
  types : MerkleTypes S
  /-- The types for the script builder. -/
  builder : BuilderTypes S

end BtcLean.Impl.ISA.RV64.Chain
