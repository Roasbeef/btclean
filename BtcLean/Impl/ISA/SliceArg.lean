import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.ShaReply

/-!
  # A Go slice in three registers

  The Go calling convention passes a slice as its address, its length and its
  capacity. A callee that only reads the bytes needs them in readable memory
  outside its own stack area.

  Checked claims:
  * The length and the bytes of such an argument determine each other.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A slice in three registers holds these bytes, which the call may read. -/
structure SliceArg (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory)
    (ptr len cap : Word) (bytes : List UInt8) : Prop where
  /-- The length. -/
  size : len = word bytes.length
  /-- The slice fits its capacity, which is a positive machine integer. -/
  room : bytes.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63
  /-- The bytes may be read, and they lie outside the stack of the call. -/
  source : Source p H a m ptr bytes.length
  /-- The bytes. -/
  bytes : ShaReply.argument m ptr len = bytes

/-- The length of the byte string is the length in the register. -/
theorem SliceArg.length {p : Permissions} {H : GoHeap} {a : StackArea} {m : Memory}
    {ptr len cap : Word} {bytes : List UInt8} (h : SliceArg p H a m ptr len cap bytes) :
    len.toNat = bytes.length := by
  rw [← h.bytes]
  simp [ShaReply.argument]

end BtcLean.Impl.ISA
