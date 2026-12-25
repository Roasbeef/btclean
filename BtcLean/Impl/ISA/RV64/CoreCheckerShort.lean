import BtcLean.Impl.ISA.RV64.CoreVectorStorage

/-!
  # The shortened signature of the RV64 ECDSA checker

  The checker copies the signature and then drops its last byte, the hash
  type. The vector keeps the block of the copy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The vector after the copy: the start, the end and the end of the
block. The block has one more byte than the contents. -/
structure Shortened (sp a : Word) (body : List UInt8) (m : Memory) : Prop where
  /-- The block is not null. -/
  some : a ≠ 0
  /-- The start. -/
  first : readLE m (sp + 8#64) 8 = a
  /-- The end. -/
  last : readLE m (sp + 16#64) 8 = a + word body.length
  /-- The end of the block. -/
  stop : readLE m (sp + 24#64) 8 = a + word (body.length + 1)
  /-- The contents. -/
  body : ShaReply.argument m a (word body.length) = body

end BtcLean.Impl.ISA.RV64.CoreSpend
