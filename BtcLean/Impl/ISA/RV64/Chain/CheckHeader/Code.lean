import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.BlockImages.CoreUintRV64
import BtcLean.Impl.ISA.RV64.Chain.Hasher
import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
  # The code of the header checks of Core on RV64

  Checked claims:
  * `HeaderCode.frozen`: changes of writable bytes keep the code.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {m heap : Memory}

/-- The functions that the header checks consist of are in memory. -/
structure HeaderCode (p : Permissions) (m : Memory) : Prop where
  /-- The functions for headers. -/
  header : Linked p CoreHeaderRV64.image m
  /-- The numbers of 256 bits. -/
  uint : Linked p CoreUintRV64.image m
  /-- The strings and the state. -/
  text : Linked p CoreBlockRV64.image m
  /-- The hasher. -/
  hasher : Linked p hasherImage m

/-- The code survives changes of writable bytes. -/
theorem HeaderCode.frozen (h : HeaderCode p m) (keep : Frozen p m heap) : HeaderCode p heap :=
  ⟨h.header.frozen keep, h.uint.frozen keep, h.text.frozen keep, h.hasher.frozen keep⟩

end BtcLean.Impl.ISA.RV64.Chain
