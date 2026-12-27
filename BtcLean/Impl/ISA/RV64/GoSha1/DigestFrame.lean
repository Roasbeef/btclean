import BtcLean.Impl.ISA.RV64.GoSha1.Program

/-!
  # The frame of btcd's checkSum for SHA-1 on RV64

  Checked claims:
  * The record names what holds in every part of the function.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The state after the entry of checkSum. Only the bytes in `qs` differ from
the start. -/
structure DigestFrame (p : Permissions) (m : Memory) (r : Nat → Word) (qs : List (Word × Nat))
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - 136#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The saved return address. -/
  link : readLE heap (r 2 - 136#64) 8 = r 1
  /-- The saved digest. -/
  ptr : readLE heap (r 2 + 32#64) 8 = r 10
  /-- The memory that differs. -/
  changes : Changes qs m heap

end BtcLean.Impl.ISA.RV64.GoSha1
