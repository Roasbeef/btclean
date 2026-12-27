import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # The stack frame of the function that enlarges the header table on RV64

  Checked claims:
  * `GrowFrame.copied`: the frame survives a step that keeps its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The memory of the frame. The registers were `r` at the start. -/
structure GrowFrame (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreIndexRV64.image heap
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 56#64) 8 = readLE heap cell 8

variable {p : Permissions} {lib : Library} {cell : Word} {r : Nat → Word} {mid heap : Memory}

/-- The frame survives a step that keeps its bytes. -/
theorem GrowFrame.copied (h : GrowFrame p lib cell r mid) (same : Frozen p mid heap)
    (frame : Copy mid heap (r 2 - 64#64) (r 2 - 64#64) 64) : GrowFrame p lib cell r heap := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := h
  have guard : Copy mid heap cell cell 8 := fixed_copy same host.guardFixed
  have host := host.frozen same
  have code := code.frozen same
  constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
