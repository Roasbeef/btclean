import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.X86.Chain.CopyIndex

/-!
  # The copy loops of Core's script reader on x86-64

  The reader copies the data of a token byte by byte. One loop fills a block of
  sufficient size, the other one fills a new block.

  Checked claims:
  * `readFill`, `readMove`: after the loop the block has the data, and no other
    byte has changed.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt Spells)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs src d : Word} {u v : Nat → Word} {g : Flags}
  {data : List UInt8} {heap : Memory}

set_option maxRecDepth 65536 in
/-- The loop that fills a block of sufficient size. -/
theorem readFill (some : 0 < data.length) (code : Linked p CoreBlockAMD64.image heap)
    (source : BytesAt (user p) src data heap)
    (dst : Owned (reads p) (writes p) 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (now : Copying 0 9 8 1 [3, 4, 5, 12, 13, 14, 15] src d data.length v 0 u) :
    Leads p lib ⟨coreAMD64GetScriptOpBase + 640#64, u, g, heap, fs⟩
      (Reached (coreAMD64GetScriptOpBase + 657#64) fs fun q out =>
        Changes [(d, data.length)] heap out ∧ Spells d data out ∧
          Copying 0 9 8 1 [3, 4, 5, 12, 13, 14, 15] src d data.length v data.length q) := by
  refine leads_indexLoop some (fun i u g heap lt same from_ to_ now => ?_) source dst wrap now
  obtain ⟨u0, u9, u8, u1, df, kept⟩ := now
  have code' := code.frozen same .getScriptOp
  x_run code' 657 640
  refine copied_byte lt (by omega) (by rfl) (by region) (by x_fact; exact clip_byte _ _)
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓readPut]
    exact (BitVec.ofNat_add ..).symm
  iterate 4 x_fact
  · x_keeps

set_option maxRecDepth 65536 in
/-- The loop that fills a new block. -/
theorem readMove (some : 0 < data.length) (code : Linked p CoreBlockAMD64.image heap)
    (source : BytesAt (user p) src data heap)
    (dst : Owned (reads p) (writes p) 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (now : Copying 2 15 13 0 [3, 4, 5, 8, 12, 14] src d data.length v 0 u) :
    Leads p lib ⟨coreAMD64GetScriptOpBase + 432#64, u, g, heap, fs⟩
      (Reached (coreAMD64GetScriptOpBase + 450#64) fs fun q out =>
        Changes [(d, data.length)] heap out ∧ Spells d data out ∧
          Copying 2 15 13 0 [3, 4, 5, 8, 12, 14] src d data.length v data.length q) := by
  refine leads_indexLoop some (fun i u g heap lt same from_ to_ now => ?_) source dst wrap now
  obtain ⟨u2, u15, u13, u0, df, kept⟩ := now
  have code' := code.frozen same .getScriptOp
  x_run code' 450 432
  refine copied_byte lt (by omega) (by rfl) (by region) (by x_fact; exact clip_byte _ _)
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓readPut]
    exact (BitVec.ofNat_add ..).symm
  iterate 4 x_fact
  · x_keeps

end BtcLean.Impl.ISA.X86.Chain
