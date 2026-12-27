import BtcLean.Impl.ISA.RV64.GoSha256.BlockData
import BtcLean.Impl.ISA.RV64.GoSha256.Places

/-!
  # The memory of btcd's SHA-256 block function

  Checked claims:

  * the loop can continue after changes of the bytes that it may write
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide (Frozen)

/-- What the caller of the loop establishes. -/
structure Places.Ready (P : Places) (p : Permissions) (m : Memory) : Prop where
  /-- The code and the constants. -/
  data : BlockData p m
  /-- The frame can be written. -/
  frame : Owned p.readable p.writable 8 P.frame
  /-- The chaining words can be written. -/
  state : Owned p.readable p.writable 8 (P.state, 32)
  /-- The message can be read. -/
  chunk : Shown p.readable 1 P.message
  /-- The message is not written. -/
  chunkFixed : Fixed p.writable P.message
  /-- The size of the message has no overflow. -/
  size : 64 * P.count < 2 ^ 64
  /-- The frame does not overlap the chaining words. -/
  apart : Apart P.frame (P.state, 32)

variable {p : Permissions} {P : Places} {m heap : Memory}

/-- So the loop can continue after changes of writable bytes. -/
theorem Places.Ready.frozen (h : P.Ready p m) (keep : Frozen p m heap) : P.Ready p heap :=
  { h with data := h.data.frozen keep }

end BtcLean.Impl.ISA.RV64.GoSha256
