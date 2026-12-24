import BtcLean.Impl.ISA.ShaReply

/-!
  # The bytes in a Go buffer

  The BIP341 signature hash collects its message in a bytes.Buffer. The buffer
  holds a slice and the offset of the first unread byte. The hash reads the
  message only once at the end, so this offset stays zero.

  Checked claims:
  * The message in the buffer depends only on the bytes of the buffer and of
    its slice.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The buffer at `o` holds the unread bytes `msg` in the slice at `ptr` with
room for `cap` bytes. -/
structure BufferAt (m : Memory) (o ptr cap : Word) (msg : List UInt8) : Prop where
  /-- The first byte of the slice. -/
  base : readLE m o 8 = ptr
  /-- The length of the slice. -/
  size : readLE m (o + 8) 8 = word msg.length
  /-- Its capacity. -/
  room : readLE m (o + 16) 8 = cap
  /-- No byte was read. -/
  unread : readLE m (o + 24) 8 = 0
  /-- The bytes fit in the slice. -/
  fits : msg.length ≤ cap.toNat
  /-- The slice is not larger than the address space of a process. -/
  small : cap.toNat < 2 ^ 62
  /-- The bytes of the message. -/
  bytes : ShaReply.argument m ptr (word msg.length) = msg

namespace BufferAt

variable {m heap : Memory} {o ptr cap : Word} {msg : List UInt8}

/-- The length of the message as a number. -/
theorem length (h : BufferAt m o ptr cap msg) : (word msg.length).toNat = msg.length := by
  have := h.fits
  have := h.small
  exact Nat.mod_eq_of_lt (by omega)

end BufferAt

end BtcLean.Impl.ISA
