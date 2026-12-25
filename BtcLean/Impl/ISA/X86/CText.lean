import BtcLean.Impl.ISA.X86.HeapLibrary

/-!
  # Texts that end with a zero byte

  C functions find the end of a text by its first zero byte.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The bytes `text` at `a` end with the first zero byte. -/
structure CText (p : Permissions) (m : Memory) (a : Word) (text : List UInt8) : Prop where
  /-- The text and the zero byte can be read. -/
  read : UserSpan p.readable a (text.length + 1)
  /-- The text. -/
  data : ShaReply.argument m a (word text.length) = text
  /-- The zero byte. -/
  stop : m (a + word text.length) = 0#8
  /-- There is no earlier one. -/
  plain : (0 : UInt8) ∉ text

end BtcLean.Impl.ISA.X86
