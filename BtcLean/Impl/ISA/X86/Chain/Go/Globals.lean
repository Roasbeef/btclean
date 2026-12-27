import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.Text
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The global data that the block checks of btcd read on x86-64

  The linked binary has the type of the errors and the limits for their
  messages among its constants. The code compares with immediate operands, so
  the proofs do not need the values of the limits. The variable `zeroHash` is
  never written.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.ISA.RV64.Go (Constant Given Text)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The global data is in memory, and no function changes it. -/
structure Globals (G : Program) (S : Given) : Prop where
  /-- The type `RuleError`. -/
  ruleError : Constant S btcdAMD64RuleErrorTypeBase btcdAMD64RuleErrorType
  /-- The table of small numbers. -/
  numbers : Within S.I (0xaf5e00#64, 2048)
  /-- It can be read. -/
  numbersShown : Shown (reads G.p) 8 (0xaf5e00#64, 2048)
  /-- The limits in the messages. -/
  limits : Within S.I (0xaf8000#64, 1024)
  /-- They can be read. -/
  limitsShown : Shown (reads G.p) 8 (0xaf8000#64, 1024)
  /-- The variable `zeroHash`. -/
  zeroHash : Text G.base S 0xfd60e0#64 (List.replicate 32 0)

end BtcLean.Impl.ISA.X86.Go
