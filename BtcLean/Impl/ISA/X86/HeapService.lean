import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.Btcd.RiscV.Execution
import BtcLean.Impl.ISA.MemmoveImage
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The storage functions called by x86-64 Core

  The prevector code calls malloc, realloc and free through their PLT
  stubs. The vector code calls operator new and the sized delete. Byte
  copies call memmove.

  Checked claims:
  * The entries have distinct linked addresses, so the program counter
    selects one service.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

/-- Linked address of realloc@plt. FindAndDelete +620 and prevector +93
call it. The image tables do not list the stub's bytes. -/
def coreAMD64ReallocPLTBase : Word := 0x5a270

/-- The storage functions reached from the signature helper. -/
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
  deriving DecidableEq

/-- The linked entry of each function. -/
def HeapService.base : HeapService → Word
  | .malloc => coreAMD64MallocPLTBase
  | .realloc => coreAMD64ReallocPLTBase
  | .free => coreAMD64FreePLTBase
  | .new => coreAMD64OperatorNewBase
  | .delete => coreAMD64SizedDeleteBase
  | .move => coreAMD64MemmovePLTBase

/-- The entry address identifies the function. -/
theorem HeapService.base_inj {a b : HeapService} (h : a.base = b.base) : a = b := by
  revert h
  cases a <;> cases b <;> decide

end BtcLean.Impl.ISA.X86
