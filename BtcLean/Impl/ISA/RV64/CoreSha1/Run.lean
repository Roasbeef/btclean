import BtcLean.Impl.ISA.Reflect.Gives
import BtcLean.Impl.ISA.RV64.CoreSha1.Transform
import BtcLean.Impl.ISA.RV64.CoreShortHash.BlockRun

/-!
  # The checked run of the SHA-1 block function on RV64

  The kernel computes each comparison.

  Checked claims:

  * the chaining words at the return are the result of the compression function
    in `BtcLean/Crypto`
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha1

open BtcLean.Impl.ISA.Reflect
open CoreShortHash (BlockRun)

/-- The recorded states and the comparisons between them. -/
noncomputable def run : BlockRun .sha1 where
  code := transformCode
  frame := 304
  table := table
  body := body
  restore := restore
  restored := restored
  news := news
  frameSize := by decide
  ready := by
    change table.mask = lanes capacity
    decide +kernel
  opens := by decide +kernel
  first := body.leads
  second := restored.leads
  compressed := Reflect.eq_of_gives (by decide +kernel)
  guard := by decide +kernel
  test := ⟨0x20, 2, (congrArg _ (show body.pc = 0x66162c by decide +kernel)).trans rfl⟩
  next := by decide +kernel
  same := by decide +kernel
  even := by decide +kernel
  back := ⟨2, (congrArg _ (show restored.pc = 0x66164a by decide +kernel)).trans rfl⟩
  link := Value.eq_of_same (by decide +kernel)
  regs := by decide +kernel
  state := by decide +kernel

end BtcLean.Impl.ISA.RV64.CoreSha1
