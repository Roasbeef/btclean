import BtcLean.Impl.ISA.RV64.CoreRipemd160.TransformCode
import BtcLean.Impl.ISA.RV64.CoreShortHash.BlockShape
import BtcLean.Impl.ISA.RV64.Reflect.Generate

/-!
  # A checked run of Core's RIPEMD-160 block function on RV64
-/

namespace BtcLean.Impl.ISA.RV64.CoreRipemd160

open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Reflect hiding Expr
open CoreShortHash (blockShapes blockStart blockPhases reverseEntry)

/-- The memory of the function. The frame has 288 bytes. -/
def transformShapes : List Shape := blockShapes 288

/-- The state at the entry. -/
def transformStart : Snapshot := blockStart .ripemd160 0x65d552 288

/-- The phases of the function. -/
def transformPhases : List Phase := blockPhases .ripemd160 2435 0x65f8f6

reflect_run transformCode transformShapes reverseEntry 22 transformStart transformPhases

end BtcLean.Impl.ISA.RV64.CoreRipemd160
