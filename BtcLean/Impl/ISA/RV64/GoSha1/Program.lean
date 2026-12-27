import BtcLean.Impl.ISA.BlockImages.GoSha1RV64
import BtcLean.Impl.ISA.RV64.GoMove.Move
import BtcLean.Impl.ISA.RV64.GoSha1.Block

/-!
  # btcd's SHA-1 functions in the RV64 program

  The methods of the digest call the block function and `runtime.memmove`. They
  first read a variable that is set only in the FIPS mode of Go.

  Checked claims:
  * The linked code stays in place after every change of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The variable `crypto/fips140.enabled`. -/
abbrev fipsEnabled : Word × Nat := (0xa9b7d3#64, 1)

/-- The code and the data of the hash functions in memory. -/
structure Program (p : Permissions) (m : Memory) : Prop where
  /-- The methods are loaded. -/
  methods : Linked p GoSha1RV64.image m
  /-- The block function is loaded. -/
  block : blockCode.Loaded p m
  /-- The copy function of the runtime is loaded. -/
  move : Loaded p (GoMoveRV64.image .memmove) m
  /-- The variable of the FIPS mode can be read. -/
  flag : Shown p.readable 1 fipsEnabled
  /-- It is never written. -/
  flagFixed : Fixed p.writable fipsEnabled
  /-- The FIPS mode is off. -/
  off : readLE m 0xa9b7d3#64 1 = 0#64

variable {p : Permissions} {m heap : Memory}

/-- The program stays in place. -/
theorem Program.frozen (h : Program p m) (keep : Frozen p m heap) : Program p heap :=
  { h with
    methods := fun k => (h.methods k).frozen keep
    block := h.block.frozen keep
    move := h.move.frozen keep
    off := (keep.part (off := 0) (k := 1) h.flagFixed (by decide)).trans h.off }

end BtcLean.Impl.ISA.RV64.GoSha1
