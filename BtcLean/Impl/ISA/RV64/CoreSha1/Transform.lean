import BtcLean.Impl.ISA.RV64.CoreSha1.TransformCode
import BtcLean.Impl.ISA.RV64.CoreShortHash.BlockShape
import BtcLean.Impl.ISA.RV64.Reflect.Generate

/-!
  # A checked run of Core's SHA-1 block function on RV64
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha1

open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Reflect hiding Expr
open CoreShortHash (blockShapes blockStart blockPhases reverseEntry)

/-- The memory of the function. The frame has 304 bytes. -/
def transformShapes : List Shape := blockShapes 304

/-- The state at the entry. -/
def transformStart : Snapshot := blockStart .sha1 0x65fbca 304

/-- The phases of the function. -/
def transformPhases : List Phase := blockPhases .sha1 1842 0x66162e

reflect_run transformCode transformShapes reverseEntry 22 transformStart transformPhases

end BtcLean.Impl.ISA.RV64.CoreSha1
