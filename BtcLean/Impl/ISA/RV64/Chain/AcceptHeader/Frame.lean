import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Code
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # The stack frame of `AcceptBlockHeader` in Core on RV64

  Checked claims:
  * `Frame.copied`: the frame survives a step that keeps its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The saved registers and the stack guard. The registers were `r` at the start. -/
structure Frame (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : Code p m
  /-- The return address. -/
  s1 : readLE m (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE m (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE m (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE m (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE m (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE m (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE m (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE m (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE m (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE m (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE m (r 2 - 88#64) 8 = r 25
  /-- The caller's register 26. -/
  s26 : readLE m (r 2 - 96#64) 8 = r 26
  /-- The caller's register 27. -/
  s27 : readLE m (r 2 - 104#64) 8 = r 27
  /-- The copy of the guard. -/
  sg : readLE m (r 2 - 120#64) 8 = readLE m cell 8

variable {p : Permissions} {lib : Library} {cell : Word} {r : Nat → Word} {m heap : Memory}

/-- The frame survives a step that keeps its bytes. -/
theorem Frame.copied (h : Frame p lib cell r m) (same : Frozen p m heap)
    (frame : Copy m heap (r 2 - 120#64) (r 2 - 120#64) 120) : Frame p lib cell r heap := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27,
    sg⟩ := h
  have guard : Copy m heap cell cell 8 := fixed_copy same host.guardFixed
  have host := host.frozen same
  have code := code.frozen same
  constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
