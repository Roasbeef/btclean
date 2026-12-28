import BtcLean.Impl.ISA.Reflect.Gives
import BtcLean.Impl.ISA.X86.CoreRipemd160.TransformCode
import BtcLean.Impl.ISA.X86.CoreShortHash.BlockRun
import BtcLean.Impl.ISA.X86.Reflect.Command

/-!
  # A checked run of Core's RIPEMD-160 block function on x86-64

  The kernel computes the state in front of the return and each comparison.

  Checked claims:

  * the chaining words at the return are the result of the compression function
    in `BtcLean/Crypto`
-/

namespace BtcLean.Impl.ISA.X86.CoreRipemd160

open BtcLean.Impl.ISA.X86.Reflect
open BtcLean.Impl.ISA.Reflect hiding Expr
open CoreShortHash (BlockRun blockShapes blockStart blockStages)

/-- The state at the entry. -/
def transformStart : Snapshot := blockStart .ripemd160 transformCode.base

/-- The stages of the function. -/
def transformStages : List (Stage Snapshot) := blockStages .ripemd160 1623

reflect_amd64 transformCode blockShapes 22 transformStart transformStages

/-- The recorded state and the comparisons. -/
noncomputable def run : BlockRun .ripemd160 where
  code := transformCode
  table := table
  last := last
  news := news
  ready := by
    change table.mask = lanes capacity
    decide +kernel
  opens := by decide +kernel
  leads := last.leads
  compressed := eq_of_gives (by decide +kernel)
  back := by decide +kernel
  top := by decide +kernel
  regs := by decide +kernel
  state := by decide +kernel

end BtcLean.Impl.ISA.X86.CoreRipemd160
