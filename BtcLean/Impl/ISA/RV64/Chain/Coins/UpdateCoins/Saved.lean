import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# The frame of `UpdateCoins`

Checked claims:

* `UpdateSaved.copied`: the frame survives a call that keeps its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {r : Nat → Word} {cell : Word} {mid heap : Memory}

/-- The frame of `UpdateCoins`. -/
structure UpdateSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop where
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
  /-- The height. -/
  tall : readLE heap (r 2 - 144#64) 8 = r 13
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code of the function. -/
  code : Linked p CoreCoinsRV64.image heap

/-- The frame survives a step that keeps its bytes. -/
theorem UpdateSaved.copied (h : UpdateSaved p lib cell r mid) (same : Frozen p mid heap)
    (frame : Copy mid heap (r 2 - 144#64) (r 2 - 144#64) 144) : UpdateSaved p lib cell r heap := by
  have guard := fixed_copy same h.host.guardFixed
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg, tall, host, code⟩ := h
  have host := host.frozen same
  have code := code.frozen same
  constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
