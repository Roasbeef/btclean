import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
  # The end of `CalculateSequenceLocks` in Core on RV64

  The function saves the registers of its caller and a copy of the stack guard.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.SequenceLoop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The memory that the function may change: its stack and the heights. -/
abbrev touched (r : Nat → Word) (b : Word) (n : Nat) : List (Word × Nat) :=
  [(r 2 - 4480#64, 4480), (b, 4 * n)]

/-- What the return needs. -/
structure Ending (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (b : Word) (n : Nat) (l : Int × Int) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreConnectRV64.image heap
  /-- Bytes that are not writable have their first values. -/
  still : Frozen p m heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 208#64
  /-- The lock by time. -/
  u9 : u 9 = BitVec.ofInt 64 l.2
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- The lock by height. -/
  u27 : u 27 = BitVec.ofInt 64 l.1
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4] u r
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
  /-- The changed memory. -/
  changes : Changes (touched r b n) m heap

end BtcLean.Impl.ISA.RV64.Chain.SequenceLoop
