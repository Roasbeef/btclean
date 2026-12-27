import BtcLean.Impl.ISA.BlockImages.BtcdWitnessRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdRootCalc
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.DigestLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.SortLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.WitnessMagic

/-!
  # What btcd's ValidateWitnessCommitment needs

  The check of the witness commitment calls functions of the runtime and of the
  hash package. It also reads the constants of the program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.BlockImages
open Go

/-- The libraries and the constants for `ValidateWitnessCommitment`. -/
structure WitnessLibs (G : Program) (S : Given) : Prop where
  /-- The runtime. -/
  rt : Runtime G
  /-- The comparison of memory. -/
  lib : BlockLibrary G
  /-- The functions that hash. -/
  msg : MessageLibrary G
  /-- The hash of a byte string. -/
  digest : DigestLibrary G
  /-- The function that stores a slice in a new object. -/
  sort : SortLibrary G
  /-- The global data. -/
  gl : Globals G S
  /-- The first bytes of a script with a commitment. -/
  magic : WitnessMagic G S
  /-- The types. -/
  types : BtcdTypes S
  /-- The types for the merkle tree. -/
  types' : MerkleTypes S
  /-- The type of an array of 32 bytes. -/
  type : Constant S btcdRV64HashBytesTypeBase btcdRV64HashBytesType
  /-- The table of bit lengths. -/
  lengths : LenTable G

end BtcLean.Impl.ISA.RV64.Chain
