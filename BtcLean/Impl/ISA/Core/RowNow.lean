import BtcLean.Impl.ISA.Core.StackRows
import BtcLean.Impl.ISA.X86.Access

/-!
  # One item of a list of byte vectors

  A routine reads the header of an item and then its bytes.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (UserSpan)

/-- What a routine reads for one item. -/
structure RowNow (can : Word → Prop) (m : Memory) (a : Word) (row : StackRow) : Prop where
  /-- The header can be read. -/
  read : UserSpan can a 24
  /-- The start of the bytes. -/
  first : readLE m a 8 = row.ptr
  /-- The end of the bytes. -/
  last : readLE m (a + 8#64) 8 = row.ptr + word row.bytes.length
  /-- There are not too many. -/
  small : row.bytes.length ≤ 4000000
  /-- The bytes can be read. -/
  source : UserSpan can row.ptr row.bytes.length
  /-- They are the contents of the item. -/
  data : ShaReply.argument m row.ptr (word row.bytes.length) = row.bytes

end BtcLean.Impl.ISA.Core
