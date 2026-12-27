import BtcLean.Impl.ISA.X86.HeapLibrary
import BtcLean.Impl.ISA.ZeroText

/-!
  # Texts that an x86-64 function can read
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The bytes `text` at `a` end with the first zero byte, and a function can
read them. -/
structure CText (p : Permissions) (m : Memory) (a : Word) (text : List UInt8) : Prop
    extends ZeroText m a text where
  /-- The text and the zero byte can be read. -/
  read : UserSpan p.readable a (text.length + 1)

end BtcLean.Impl.ISA.X86
