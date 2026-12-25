import BtcLean.Impl.Btcd.RiscV.Execution
import BtcLean.Impl.ISA.CoreThrowImages

/-!
  # The library functions behind an exception of x86-64 Core

  To throw `scriptnum_error` Core builds a text and an exception object and
  hands the object to the C++ runtime. EvalScript catches it with two more
  calls of the runtime.

  Checked claims:
  * The entries have distinct linked addresses, so the program counter
    selects one service.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages

/-- The functions of the C library and of the C++ runtime. -/
inductive ThrowService where
  /-- strlen. -/
  | length
  /-- memcpy. -/
  | copy
  /-- __cxa_allocate_exception. -/
  | allocate
  /-- The constructor of std::runtime_error from a std::string. -/
  | describe
  /-- __cxa_throw. -/
  | raise
  /-- __cxa_begin_catch. -/
  | begin
  /-- __cxa_end_catch. -/
  | finish
  deriving DecidableEq

/-- The linked entry of each function. -/
def ThrowService.base : ThrowService → Word
  | .length => coreAMD64StrlenPLTBase
  | .copy => coreAMD64MemcpyPLTBase
  | .allocate => coreAMD64AllocateExceptionBase
  | .describe => coreAMD64RuntimeErrorBase
  | .raise => coreAMD64ThrowBase
  | .begin => coreAMD64BeginCatchBase
  | .finish => coreAMD64EndCatchBase

/-- The stack that each function may use below its return link. The search
for a handler needs the most. -/
def ThrowService.depth : ThrowService → Nat
  | .raise => 16384
  | _ => 4096

/-- The entry address identifies the function. -/
theorem ThrowService.base_inj {a b : ThrowService} (h : a.base = b.base) : a = b := by
  revert h
  cases a <;> cases b <;> decide

end BtcLean.Impl.ISA.X86
