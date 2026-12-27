import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptSite
import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
# The frame of `CheckInputScripts`

The function saves 13 registers and the guard. It keeps four arguments in the frame.

Checked claims:

* `ScriptSaved.copied`: the facts survive a step that keeps the slots.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open Wide

variable {p : Permissions} {lib : Library} {r : Nat → Word} {cell : Word} {flags : Flags}
  {mid heap : Memory}

/-- The frame of `CheckInputScripts`. -/
structure ScriptSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (flags : Flags) (heap : Memory) : Prop where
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
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The caller's register 26. -/
  s26 : readLE heap (r 2 - 96#64) 8 = r 26
  /-- The caller's register 27. -/
  s27 : readLE heap (r 2 - 104#64) 8 = r 27
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 120#64) 8 = readLE heap cell 8
  /-- The address of the caches. -/
  place : readLE heap (r 2 - 736#64) 8 = r 17
  /-- The option to store the result of the whole transaction. -/
  full : readLE heap (r 2 - 720#64) 8 = r 15
  /-- The state object. -/
  state : readLE heap (r 2 - 704#64) 8 = r 11
  /-- The flags, in 4 bytes. -/
  mask : readLE heap (r 2 - 644#64) 4 = BitVec.setWidth 64 ((flagArgument flags).setWidth 32)
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code of the function. -/
  code : Linked p CoreConnectRV64.image heap

/-- The facts survive a step that keeps the slots. -/
theorem ScriptSaved.copied (h : ScriptSaved p lib cell r flags mid) (same : Frozen p mid heap)
    (place : Copy mid heap (r 2 - 736#64) (r 2 - 736#64) 8)
    (full : Copy mid heap (r 2 - 720#64) (r 2 - 720#64) 8)
    (state : Copy mid heap (r 2 - 704#64) (r 2 - 704#64) 8)
    (mask : Copy mid heap (r 2 - 644#64) (r 2 - 644#64) 4)
    (top : Copy mid heap (r 2 - 120#64) (r 2 - 120#64) 120) :
    ScriptSaved p lib cell r flags heap := by
  have guard := fixed_copy same h.host.guardFixed
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg, slot, whole, object,
    flagged, host, code⟩ := h
  have host := host.frozen same
  have code := code.frozen same
  constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
