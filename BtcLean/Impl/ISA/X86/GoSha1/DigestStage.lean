import BtcLean.Impl.ISA.GoShortStream
import BtcLean.Impl.ISA.X86.GoSha1.Program

/-!
  # The state behind the last call of Write in checkSum of SHA-1 on x86-64

  Checked claims:
  * The record names what the last part of checkSum needs.
-/

namespace BtcLean.Impl.ISA.X86.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The state behind the call of Write in checkSum. The digest covers the
padded message. -/
structure DigestStage (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 4 = r 4 - 136#64
  /-- The kept registers without the frame pointer. -/
  kept : Keeps [14, 46, 47] u r
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The saved frame pointer. -/
  frame : readLE heap (r 4 - 8#64) 8 = r 5
  /-- The saved digest. -/
  ptr : readLE heap (r 4 + 32#64) 8 = r 0
  /-- The memory that differs. -/
  changes : Changes [(r 0, 104), (r 4 - 408#64, 408), (r 4 + 8#64, 32)] m heap
  /-- The digest covers these bytes. -/
  stream : GoShortDigest.Stream .sha1 heap (r 0)
    (msg ++ Core.ShortHash.sha1.padding msg.length)

end BtcLean.Impl.ISA.X86.GoSha1
