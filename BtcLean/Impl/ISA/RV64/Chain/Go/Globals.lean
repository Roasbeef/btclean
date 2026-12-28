import BtcLean.Impl.ISA.BlockImages.BtcdSanityRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # The global data that the block checks of btcd read

  The linked binary has the limits of the block checks and the type of their
  errors among its constants. The variable `zeroHash` is never written.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages

/-- The global data is in memory, and no function changes it. -/
structure Globals (G : Program) (S : Given) : Prop where
  /-- The type `RuleError`. -/
  ruleError : Constant S btcdRV64RuleErrorTypeBase btcdRV64RuleErrorType
  /-- The limits of amounts, sizes and counts. -/
  limits : Constant S btcdRV64LimitsBase btcdRV64Limits
  /-- They can be read. -/
  limitsShown : Shown G.p.readable 8 (btcdRV64LimitsBase, 1200)
  /-- The limits of the script of a coinbase transaction. -/
  scripts : Constant S btcdRV64ScriptLimitsBase btcdRV64ScriptLimits
  /-- They can be read. -/
  scriptsShown : Shown G.p.readable 8 (btcdRV64ScriptLimitsBase, 1008)
  /-- The variable `zeroHash`. -/
  zeroHash : Text G S 0xaac120#64 (List.replicate 32 0)

/-- The address of the method table of `RuleError`. An error value with this
address in X10 is a RuleError. -/
abbrev ruleErrorTable : BitVec 64 := 0x5e72e8#64

end BtcLean.Impl.ISA.RV64.Go
