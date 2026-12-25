import BtcLean.Impl.Btcd.RiscV.Execution
import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The storage functions called by RV64 Core

  The prevector code calls malloc, realloc and free through their PLT
  stubs. The vector code calls operator new and the sized delete. Byte
  copies call memmove or memcpy.

  Checked claims:
  * The entries have distinct linked addresses, so the program counter
    selects one service.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- Linked address of realloc@plt. FindAndDelete and the prevector code call
it. The image tables do not list the stub's bytes. -/
def coreRV64ReallocPLTBase : Word := 0x60cd0

/-- The storage functions reached from the interpreter. -/
inductive HeapService where
  /-- malloc. -/
  | malloc
  /-- realloc. -/
  | realloc
  /-- free. -/
  | free
  /-- operator new. -/
  | new
  /-- operator delete with a size. -/
  | delete
  /-- memmove. -/
  | move
  /-- memcpy. -/
  | copy
  deriving DecidableEq

/-- The linked entry of each function. -/
def HeapService.base : HeapService → Word
  | .malloc => coreRV64MallocPLTBase
  | .realloc => coreRV64ReallocPLTBase
  | .free => coreRV64FreePLTBase
  | .new => coreRV64OperatorNewBase
  | .delete => coreRV64SizedDeleteBase
  | .move => coreRV64MemmovePLTBase
  | .copy => coreRV64MemcpyPLTBase

/-- The entry address identifies the function. -/
theorem HeapService.base_inj {a b : HeapService} (h : a.base = b.base) : a = b := by
  revert h
  cases a <;> cases b <;> decide

end BtcLean.Impl.ISA.RV64.CoreSpend
