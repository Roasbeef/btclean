import BtcLean.Impl.ISA.BlockImages.GoRipemd160RV64
import BtcLean.Impl.ISA.RV64.GoMove.Move
import BtcLean.Impl.ISA.RV64.GoRipemd160.Block

/-!
  # btcd's RIPEMD-160 functions in the RV64 program

  The methods of the digest call the block function and `runtime.memmove`.

  Checked claims:
  * The linked code stays in place after every change of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The code and the data of the hash functions in memory. -/
structure Program (p : Permissions) (m : Memory) : Prop where
  /-- The methods are loaded. -/
  methods : Linked p GoRipemd160RV64.image m
  /-- The block function and its tables are loaded. -/
  block : BlockData p m
  /-- The copy function of the runtime is loaded. -/
  move : Loaded p (GoMoveRV64.image .memmove) m

variable {p : Permissions} {m heap : Memory}

/-- The program stays in place. -/
theorem Program.frozen (h : Program p m) (keep : Frozen p m heap) : Program p heap where
  methods k := (h.methods k).frozen keep
  block := h.block.frozen keep
  move := h.move.frozen keep

end BtcLean.Impl.ISA.RV64.GoRipemd160
