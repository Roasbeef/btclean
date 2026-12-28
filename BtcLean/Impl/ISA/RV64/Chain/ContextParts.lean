import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of CheckBlockHeaderContext in btcd on RV64

  The function has 1380 bytes. Each part ends behind a call, a jump or a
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
def contextVersionBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 314 378

/-- The bytes of the error for an old version. -/
def contextVersionErrorBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 378 466

/-- The bytes of the hash of the header. -/
def contextHashBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 466 754

/-- The bytes of the checkpoints. -/
def contextCheckpointBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 754 838

/-- The bytes of the error for an old fork. -/
def contextForkErrorBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 838 986

/-- The bytes of the error for another hash. -/
def contextMismatchBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 986 1072

/-- The bytes of the returns. -/
def contextReturnsBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 1072 1096

/-- The bytes of the error for an early time. -/
def contextTimeErrorBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 1096 1242

/-- The bytes of the error for a wrong target. -/
def contextBitsErrorBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 1242 1366

/-- The bytes of the return after a failed call. -/
def contextRestBytes : Array (BitVec 8) := bytes! btcdRV64HeaderContext 1366 1380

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
  | .versionError => ⟨0x2fae92#64, contextVersionErrorBytes⟩
  | .hash => ⟨0x2faeea#64, contextHashBytes⟩
  | .checkpoint => ⟨0x2fb00a#64, contextCheckpointBytes⟩
  | .forkError => ⟨0x2fb05e#64, contextForkErrorBytes⟩
  | .mismatch => ⟨0x2fb0f2#64, contextMismatchBytes⟩
  | .returns => ⟨0x2fb148#64, contextReturnsBytes⟩
  | .timeError => ⟨0x2fb160#64, contextTimeErrorBytes⟩
  | .bitsError => ⟨0x2fb1f2#64, contextBitsErrorBytes⟩
  | .rest => ⟨0x2fb26e#64, contextRestBytes⟩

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
  · exact loaded_part whole 378 rfl rfl rfl (by decide)
  · exact loaded_part whole 466 rfl rfl rfl (by decide)
  · exact loaded_part whole 754 rfl rfl rfl (by decide)
  · exact loaded_part whole 838 rfl rfl rfl (by decide)
  · exact loaded_part whole 986 rfl rfl rfl (by decide)
  · exact loaded_part whole 1072 rfl rfl rfl (by decide)
  · exact loaded_part whole 1096 rfl rfl rfl (by decide)
  · exact loaded_part whole 1242 rfl rfl rfl (by decide)
  · exact loaded_part whole 1366 rfl rfl rfl (by decide)

end BtcLean.Impl.ISA.RV64.Chain
