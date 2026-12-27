import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.X86.Chain.Hasher

/-!
  # The code of the header checks of Core on x86-64

  Checked claims:
  * `HeaderCode.frozen`: changes of writable bytes keep the code.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {m heap : Memory}

/-- The functions that the header checks consist of are in memory. -/
structure HeaderCode (p : Permissions) (m : Memory) : Prop where
  /-- The functions for headers. -/
  header : Linked p CoreHeaderAMD64.image m
  /-- The numbers of 256 bits. -/
  uint : Linked p CoreUintAMD64.image m
  /-- The strings and the state. -/
  text : Linked p CoreBlockAMD64.image m
  /-- The hasher. -/
  hasher : Linked p hasherImage m

/-- The code survives changes of writable bytes. -/
theorem HeaderCode.frozen (h : HeaderCode p m) (keep : Frozen (user p) m heap) :
    HeaderCode p heap :=
  ⟨h.header.frozen keep, h.uint.frozen keep, h.text.frozen keep, h.hasher.frozen keep⟩

end BtcLean.Impl.ISA.X86.Chain
