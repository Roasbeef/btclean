import BtcLean.Impl.ISA.GoSource

/-!
  # The name of an opcode in btcd's table on x86-64

  abstractVerify starts its message with the name from the record of the opcode.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

/-- The record of an opcode belongs to the inputs, and its name can be read. -/
structure Named (p : Permissions) (I : Word → Prop) (start : Memory) (op : Word) : Prop where
  /-- The record can be read. -/
  read : Span p.readable op 32
  /-- The record is an input. -/
  fixed : Span I op 32
  /-- The name can be read. -/
  name : Span p.readable (readLE start (op + 8) 8) (readLE start (op + 16) 8).toNat

end BtcLean.Impl.ISA.X86
