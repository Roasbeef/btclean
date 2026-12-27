import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.BlockImages.CoreConnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
# The frame of Core's count for a witness program on x86-64

Checked claims:

* `ItemFrame.copied`: the frame survives a step that keeps its bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (fixed_copy)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {r : Nat → Word} {m mid heap : Memory}

/-- The memory of the function's frame. -/
structure ItemFrame (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop where
  /-- The code of the function. -/
  code : Linked p CoreConnectAMD64.image heap
  /-- The code of the count for a script. -/
  callees : Linked p CoreBlockAMD64.image heap
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's register 12. -/
  s12 : readLE heap (r 4 - 8#64) 8 = r 12
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 16#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 24#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 32#64) 8 = readLE heap (fs + 40#64) 8

/-- The frame survives a step that keeps its bytes. -/
theorem ItemFrame.copied (h : ItemFrame p fs r m mid) (host : Host p lib fs)
    (same : Frozen (user p) mid heap) (frame : Copy mid heap (r 4 - 32#64) (r 4 - 32#64) 40) :
    ItemFrame p fs r m heap := by
  obtain ⟨code, callees, back, s12, s5, s3, sg⟩ := h
  have guard := fixed_copy (p := user p) same host.guardFixed
  have code := code.frozen same
  have callees := callees.frozen same
  constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
