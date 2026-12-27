import BtcLean.Impl.ISA.BlockImages.GoHash160AMD64
import BtcLean.Impl.ISA.X86.GoRipemd160.Program
import BtcLean.Impl.ISA.X86.GoSha256.Program

/-!
  # btcd's Hash160 in the x86-64 program

  Hash160 calls Sum256 and then Ripemd160.

  Checked claims:
  * The linked code stays in place after every change of writable bytes.
-/

namespace BtcLean.Impl.ISA.X86.GoHash160

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The code and the data of Hash160 and of the two hash functions in memory. -/
structure Program (p : Permissions) (m : Memory) : Prop where
  /-- Hash160 is loaded. -/
  code : Linked p GoHash160AMD64.image m
  /-- SHA-256 is loaded. -/
  sha : GoSha256.Program p m
  /-- RIPEMD-160 is loaded. -/
  ripemd : GoRipemd160.Program p m

variable {p : Permissions} {m heap : Memory}

/-- The program stays in place. -/
theorem Program.frozen (h : Program p m) (keep : Frozen (user p) m heap) : Program p heap where
  code := h.code.frozen keep
  sha := h.sha.frozen keep
  ripemd := h.ripemd.frozen keep

end BtcLean.Impl.ISA.X86.GoHash160
