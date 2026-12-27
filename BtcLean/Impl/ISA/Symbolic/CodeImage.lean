/-!
  # One function of a linked program

  A family of images lists the functions of a module. A proof can then assume
  once that all of them are in memory.
-/

namespace BtcLean.Impl.ISA

/-- The linked address and the bytes of a function. -/
structure CodeImage where
  /-- The address of the first byte. -/
  base : BitVec 64
  /-- The machine code. -/
  bytes : Array (BitVec 8)

end BtcLean.Impl.ISA
