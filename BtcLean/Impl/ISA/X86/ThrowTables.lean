import BtcLean.Impl.ISA.CoreOpcodeImages
import BtcLean.Impl.ISA.CoreThrowImages
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.UnwindTable

/-!
  # Where a number that is too long leads on x86-64

  The constructor of `CScriptNum` throws at one place for a number that is
  too long. EvalScript calls the constructor at twelve places.

  Checked claims:
  * `numberRow`: the constructor does not catch its own exception. Its frame
    record says where RBX, RBP and R12 of the caller are.
  * `evalRow`: at all twelve places EvalScript catches every exception with
    the code at 23547, and there are no arguments on the stack.

  Both follow from the bytes of the exception tables of the binary.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.EvalImages

/-- The tables of the `CScriptNum` constructor. -/
def numberTables : Unwind.Entry where
  place := coreAMD64NumberFrameBase.toNat
  frame := coreAMD64NumberFrame
  commonPlace := coreAMD64FrameCommonBase.toNat
  common := coreAMD64FrameCommon
  tablePlace := coreAMD64NumberHandlersBase.toNat
  table := coreAMD64NumberHandlers

/-- The tables of EvalScript. -/
def evalTables : Unwind.Entry where
  place := coreAMD64EvalFrameBase.toNat
  frame := coreAMD64EvalFrame
  commonPlace := coreAMD64FrameCommonBase.toNat
  common := coreAMD64FrameCommon
  tablePlace := coreAMD64EvalHandlersBase.toNat
  table := coreAMD64EvalHandlers

/-- The offsets behind the calls of the constructor in EvalScript. -/
def numberCalls : List Nat :=
  [2527, 3161, 3591, 6374, 6552, 11938, 11992, 14207, 14307, 14361, 15871, 20446]

/-- The offset behind the call of the runtime in the constructor. -/
def numberThrow : Nat := 307

/-- The constructor passes the exception on. -/
theorem numberRow : numberTables.row (coreAMD64ReadNumberBase.toNat + numberThrow) =
    some (.up, ⟨7, 80, [(3, 32), (6, 24), (12, 16), (16, 8)], 0⟩) := by
  decide +kernel

/-- The constructor is not EvalScript. -/
theorem numberRow_none : ∀ o ∈ numberCalls,
    numberTables.row (coreAMD64EvalScriptBase.toNat + o) = none := by
  decide +kernel

/-- EvalScript catches the exception at every call of the constructor. -/
theorem evalRow : ∀ o ∈ numberCalls, evalTables.row (coreAMD64EvalScriptBase.toNat + o) =
    some (.all (coreAMD64EvalScriptBase.toNat + 23547),
      ⟨6, 16, [(3, 56), (12, 48), (13, 40), (14, 32), (15, 24), (6, 16), (16, 8)], 0⟩) := by
  decide +kernel

end BtcLean.Impl.ISA.X86
