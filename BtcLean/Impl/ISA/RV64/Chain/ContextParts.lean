import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of CheckBlockHeaderContext in btcd on RV64

  The function has 1378 bytes. Each part ends behind a call, a jump or a
  return.

  Checked claims:
  * `context_parts`: the parts are loaded with the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The bytes of the heights, the parameters and the compact target. -/
def contextStartBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 0 174

/-- The bytes of the median time. -/
def contextMedianBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 174 226

/-- The bytes of the rule against time warps. -/
def contextWarpBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 226 314

/-- The bytes of the version rule. -/
def contextVersionBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 314 376

/-- The bytes of the error for an old version. -/
def contextVersionErrorBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 376 464

/-- The bytes of the hash of the header. -/
def contextHashBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 464 752

/-- The bytes of the checkpoints. -/
def contextCheckpointBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 752 836

/-- The bytes of the error for an old fork. -/
def contextForkErrorBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 836 984

/-- The bytes of the error for another hash. -/
def contextMismatchBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 984 1070

/-- The bytes of the returns. -/
def contextReturnsBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 1070 1094

/-- The bytes of the error for an early time. -/
def contextTimeErrorBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 1094 1240

/-- The bytes of the error for a wrong target. -/
def contextBitsErrorBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 1240 1364

/-- The bytes of the return after a failed call. -/
def contextRestBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 1364 1378

/-- The parts of CheckBlockHeaderContext. -/
inductive ContextPart where
  /-- It has the heights, the parameters and the compact target. -/
  | start
  /-- It has the median time. -/
  | median
  /-- It has the rule against time warps. -/
  | warp
  /-- It has the version rule. -/
  | version
  /-- It has the error for an old version. -/
  | versionError
  /-- It has the hash of the header. -/
  | hash
  /-- It has the checkpoints. -/
  | checkpoint
  /-- It has the error for an old fork. -/
  | forkError
  /-- It has the error for another hash. -/
  | mismatch
  /-- It has the returns. -/
  | returns
  /-- It has the error for an early time. -/
  | timeError
  /-- It has the error for a wrong target. -/
  | bitsError
  /-- It has the return after a failed call. -/
  | rest

/-- The image of each part. -/
def ContextPart.image : ContextPart → CodeImage
  | .start => ⟨0x2fad18#64, contextStartBytes⟩
  | .median => ⟨0x2fadc6#64, contextMedianBytes⟩
  | .warp => ⟨0x2fadfa#64, contextWarpBytes⟩
  | .version => ⟨0x2fae52#64, contextVersionBytes⟩
  | .versionError => ⟨0x2fae90#64, contextVersionErrorBytes⟩
  | .hash => ⟨0x2faee8#64, contextHashBytes⟩
  | .checkpoint => ⟨0x305480#64, contextCheckpointBytes⟩
  | .forkError => ⟨0x2fb05c#64, contextForkErrorBytes⟩
  | .mismatch => ⟨0x304c18#64, contextMismatchBytes⟩
  | .returns => ⟨0x2fb146#64, contextReturnsBytes⟩
  | .timeError => ⟨0x2fb15e#64, contextTimeErrorBytes⟩
  | .bitsError => ⟨0x2fb1f0#64, contextBitsErrorBytes⟩
  | .rest => ⟨0x2fb26c#64, contextRestBytes⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem context_parts {p : Permissions} {m : Memory} (code : Linked p BtcdHeaderRV64.image m) :
    Linked p ContextPart.image m := fun k => by
  have whole := code .headerContext
  cases k
  · exact loaded_part whole 0 rfl rfl rfl (by decide)
  · exact loaded_part whole 174 rfl rfl rfl (by decide)
  · exact loaded_part whole 226 rfl rfl rfl (by decide)
  · exact loaded_part whole 314 rfl rfl rfl (by decide)
  · exact loaded_part whole 376 rfl rfl rfl (by decide)
  · exact loaded_part whole 464 rfl rfl rfl (by decide)
  · exact loaded_part whole 752 rfl rfl rfl (by decide)
  · exact loaded_part whole 836 rfl rfl rfl (by decide)
  · exact loaded_part whole 984 rfl rfl rfl (by decide)
  · exact loaded_part whole 1070 rfl rfl rfl (by decide)
  · exact loaded_part whole 1094 rfl rfl rfl (by decide)
  · exact loaded_part whole 1240 rfl rfl rfl (by decide)
  · exact loaded_part whole 1364 rfl rfl rfl (by decide)

end BtcLean.Impl.ISA.RV64.Chain
