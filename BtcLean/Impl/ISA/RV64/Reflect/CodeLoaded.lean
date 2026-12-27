import BtcLean.Impl.ISA.RV64.Reflect.CodeNumeral

/-!
  # Loaded machine code of a checked function

  Checked claims:
  * The record names what the memory and the permissions must have.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect.CodeNumeral

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- The function is loaded at its address and can run. -/
structure Loaded (c : CodeNumeral) (p : Permissions) (m : Memory) : Prop where
  /-- The memory has the bytes of the function. -/
  mapped : Mapped (BitVec.ofNat 64 c.base) c.bytes m
  /-- The bytes are executable. -/
  executable : Span p.executable (BitVec.ofNat 64 c.base) c.bytes.size

end BtcLean.Impl.ISA.RV64.Reflect.CodeNumeral
