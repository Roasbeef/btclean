import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # Caller bytes outside Core's fixed loader segments

  Each target installs the linked image and script arguments over a
  caller-supplied byte function. A section parameter carries the same
  function through the interpreter, checker and all their proofs.
  Instantiating it with the transaction image selects the input before
  execution. Earlier fixtures use a zero-filled image.
-/

namespace BtcLean.Impl.ISA.Core

/-- The initial bytes at addresses outside the loader's fixed segments. -/
class CallerMemory (Address : Type) where
  /-- The caller supplies the byte at this address before execution. -/
  bytes : Address → BitVec 8

/-- The original script fixtures fill unassigned addresses with zero. -/
instance instCallerMemoryBitVec64 : CallerMemory (BitVec 64) where
  bytes _ := 0

end BtcLean.Impl.ISA.Core
