import BtcLean.Impl.ISA.Core.StackRow
import BtcLean.Impl.ISA.RV64.Access
import BtcLean.Impl.ISA.ShaReply

/-!
  # One item of a caller's stack on RV64

  Checked claims:
  * The definition states what a routine reads for one item: its header and
    its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What a routine reads for one item. -/
structure RowNow (can : Word → Prop) (m : Memory) (a : Word) (row : StackRow) : Prop where
  /-- The header can be read. -/
  read : Span can a 24
  /-- It is aligned. -/
  even : a.toNat % 8 = 0
  /-- The start of the bytes. -/
  first : readLE m a 8 = row.ptr
  /-- The end of the bytes. -/
  last : readLE m (a + 8#64) 8 = row.ptr + word row.bytes.length
  /-- There are not too many. -/
  small : row.bytes.length ≤ 4000000
  /-- The bytes can be read. -/
  source : Span can row.ptr row.bytes.length
  /-- They are the contents of the item. -/
  data : ShaReply.argument m row.ptr (word row.bytes.length) = row.bytes

end BtcLean.Impl.ISA.RV64.CoreSpend
