import BtcLean.Impl.ISA.CoreOpcodeImages
import BtcLean.Impl.ISA.CoreThrowImages
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.UnwindTable

/-!
  # Where a number that is too long leads on RV64

  The constructor of `CScriptNum` throws at one place for a number that is
  too long. EvalScript calls the constructor at twelve places.

  Checked claims:
  * `numberRow`: the constructor does not catch its own exception. Its frame
    record says where the return address, X8, X9 and X18 of the caller are.
  * `evalRow`: at all twelve places EvalScript catches every exception with
    the code at 16880, and there are no arguments on the stack.

  Both follow from the bytes of the exception tables of the binary.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.ISA.EvalImages

/-- The tables of the `CScriptNum` constructor. -/
def numberTables : Unwind.Entry where
  place := coreRV64NumberFrameBase.toNat
  frame := coreRV64NumberFrame
  commonPlace := coreRV64FrameCommonBase.toNat
  common := coreRV64FrameCommon
  tablePlace := coreRV64NumberHandlersBase.toNat
  table := coreRV64NumberHandlers

/-- The tables of EvalScript. -/
def evalTables : Unwind.Entry where
  place := coreRV64EvalFrameBase.toNat
  frame := coreRV64EvalFrame
  commonPlace := coreRV64FrameCommonBase.toNat
  common := coreRV64FrameCommon
  tablePlace := coreRV64EvalHandlersBase.toNat
  table := coreRV64EvalHandlers

/-- The offsets behind the calls of the constructor in EvalScript. -/
def numberCalls : List Nat :=
  [1590, 2114, 2380, 3386, 4066, 5670, 6710, 6740, 8120, 8316, 8346, 10410]

/-- The offset behind the call of the runtime in the constructor. -/
def numberThrow : Nat := 268

/-- The constructor passes the exception on. -/
theorem numberRow : numberTables.row (coreRV64ReadNumberBase.toNat + numberThrow) =
    some (.up, ⟨2, 80, [(18, 32), (9, 24), (8, 16), (1, 8)], 0⟩) := by
  decide +kernel

/-- The constructor is not EvalScript. -/
theorem numberRow_none : ∀ o ∈ numberCalls,
    numberTables.row (coreRV64EvalScriptBase.toNat + o) = none := by
  decide +kernel

/-- EvalScript catches the exception at every call of the constructor. -/
theorem evalRow : ∀ o ∈ numberCalls, evalTables.row (coreRV64EvalScriptBase.toNat + o) =
    some (.all (coreRV64EvalScriptBase.toNat + 16880),
      ⟨2, 1744, [(27, 104), (26, 96), (25, 88), (24, 80), (23, 72), (22, 64), (21, 56), (20, 48),
        (8, 16), (1, 8), (19, 40), (18, 32), (9, 24)], 0⟩) := by
  decide +kernel

end BtcLean.Impl.ISA.RV64.CoreEval
