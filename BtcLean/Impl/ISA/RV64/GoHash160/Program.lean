import BtcLean.Impl.ISA.BlockImages.GoHash160RV64
import BtcLean.Impl.ISA.RV64.GoRipemd160.Program
import BtcLean.Impl.ISA.RV64.GoSha256.Program

/-!
  # btcd's Hash160 in the RV64 program

  Hash160 calls Sum256 through a jump, and then Ripemd160.

  Checked claims:
  * The linked code stays in place after every change of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.GoHash160

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The code and the data of Hash160 and of the two hash functions in memory. -/
structure Program (p : Permissions) (m : Memory) : Prop where
  /-- Hash160 and the jump are loaded. -/
  code : Linked p GoHash160RV64.image m
  /-- SHA-256 is loaded. -/
  sha : GoSha256.Program p m
  /-- RIPEMD-160 is loaded. -/
  ripemd : GoRipemd160.Program p m

variable {p : Permissions} {m heap : Memory}

/-- The program stays in place. -/
theorem Program.frozen (h : Program p m) (keep : Frozen p m heap) : Program p heap where
  code k := (h.code k).frozen keep
  sha := h.sha.frozen keep
  ripemd := h.ripemd.frozen keep

end BtcLean.Impl.ISA.RV64.GoHash160
