import BtcLean.Impl.Btcd.RiscV.Execution
import BtcLean.Impl.ISA.CoreThrowImages

/-!
  # The library functions behind a failed read of x86-64 Core

  A reader of Core that runs out of bytes, or finds a value that it refuses,
  builds a `std::ios_base::failure` and throws it. It takes three calls of the
  C++ runtime to build the object.

  Checked claims:
  * The entries have distinct linked addresses, so the program counter
    selects one service.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages

/-- Linked address of `std::iostream_category()`. -/
def coreAMD64StreamCategoryBase : Word := 0xb1e420

/-- Linked address of the constructor of `std::ios_base::failure` from a text
and an error code. -/
def coreAMD64StreamFailureBase : Word := 0xb1e4a0

/-- The functions of the C++ runtime. -/
inductive FailService where
  /-- __cxa_allocate_exception. -/
  | allocate
  /-- std::iostream_category(). -/
  | category
  /-- The constructor of std::ios_base::failure. -/
  | describe
  deriving DecidableEq

/-- The linked entry of each function. -/
def FailService.base : FailService → Word
  | .allocate => coreAMD64AllocateExceptionBase
  | .category => coreAMD64StreamCategoryBase
  | .describe => coreAMD64StreamFailureBase

/-- The entry address identifies the function. -/
theorem FailService.base_inj {a b : FailService} (h : a.base = b.base) : a = b := by
  revert h
  cases a <;> cases b <;> decide

end BtcLean.Impl.ISA.X86.Parse
