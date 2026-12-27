import BtcLean.Impl.ISA.RV64.GoSha256.Program
import BtcLean.Impl.ISA.ShaStream

/-!
  # The padded digest in btcd's checkSum on RV64

  Checked claims:
  * The record names what holds behind the call of Write.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The state behind the call of Write in checkSum. The digest covers the
padded message. -/
structure DigestStage (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - 144#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The saved return address. -/
  link : readLE heap (r 2 - 144#64) 8 = r 1
  /-- The saved digest. -/
  ptr : readLE heap (r 2 + 40#64) 8 = r 10
  /-- The memory that differs. -/
  changes : Changes [(r 10, 120), (r 2 - 304#64, 304), (r 2 + 8#64, 40)] m heap
  /-- The digest covers these bytes. -/
  stream : ShaStream.At heap (r 10) (msg ++ Sha256.padding msg.length)

end BtcLean.Impl.ISA.RV64.GoSha256
