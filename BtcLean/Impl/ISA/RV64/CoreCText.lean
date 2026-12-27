import BtcLean.Impl.ISA.RV64.Access
import BtcLean.Impl.ISA.ZeroText

/-!
  # Texts that an RV64 function can read
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The bytes `text` at `a` end with the first zero byte, and a function can
read them. -/
structure CText (p : Permissions) (m : Memory) (a : Word) (text : List UInt8) : Prop
    extends ZeroText m a text where
  /-- The text and the zero byte can be read. -/
  read : Span p.readable a (text.length + 1)

end BtcLean.Impl.ISA.RV64.CoreSpend
