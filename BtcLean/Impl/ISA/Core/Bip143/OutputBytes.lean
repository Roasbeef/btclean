import BtcLean.Impl.ISA.ShaReply
import BtcLean.Serialize.CompactSize
import BtcLean.Serialize.Codec

/-!
  # The bytes written by Core's output serializer

  The linked function takes the amount by value and the script by
  pointer. It writes the amount, the script length and the script.
-/

namespace BtcLean.Impl.ISA.Core.Bip143

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The script length encoded by a prevector header. Lengths above 28
use the external form with a bias of 29. -/
def scriptLength (m : Memory) (obj : Word) : Nat :=
  let size := (readLE m (obj + 28) 4).toNat
  if size ≤ 28 then size else size - 29

/-- The script bytes start in the header or at its external pointer. -/
def scriptData (m : Memory) (obj : Word) : Word :=
  if (readLE m (obj + 28) 4).toNat ≤ 28 then obj else readLE m obj 8

/-- The bytes that the output serializer appends for an amount
and a script object. -/
def outputBytes (m : Memory) (amount obj : Word) : List UInt8 :=
  Codec.encode (UInt64.ofBitVec amount) ++
    CompactSize.encode (UInt64.ofNat (scriptLength m obj)) ++
    ShaReply.argument m (scriptData m obj) (word (scriptLength m obj))

end BtcLean.Impl.ISA.Core.Bip143
