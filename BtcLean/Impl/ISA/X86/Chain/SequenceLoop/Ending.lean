import BtcLean.Impl.ISA.BlockImages.CoreConnectAMD64
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The end of `CalculateSequenceLocks` in Core on x86-64

  The function saves the registers of its caller and a copy of the stack guard.
-/

namespace BtcLean.Impl.ISA.X86.Chain.SequenceLoop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The memory that the function may change: its stack and the heights. -/
abbrev touched (r : Nat → Word) (b : Word) (n : Nat) : List (Word × Nat) :=
  [(r 4 - 4392#64, 4392), (b, 4 * n)]

/-- What the return needs. -/
structure Ending (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (b : Word) (n : Nat)
    (l : Int × Int) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The code. -/
  code : Linked p CoreConnectAMD64.image heap
  /-- Bytes that are not writable have their first values. -/
  still : Frozen (user p) m heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 120#64
  /-- The lock by time. -/
  u12 : u 12 = BitVec.ofInt 64 l.2
  /-- The lock by height. -/
  u13 : u 13 = (BitVec.ofInt 32 l.1).setWidth 64
  /-- The direction flag. -/
  df : Forward u
  /-- The caller's register 15. -/
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  /-- The caller's register 14. -/
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  /-- The caller's register 13. -/
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  /-- The caller's register 12. -/
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The changed memory. -/
  changes : Changes (touched r b n) m heap

end BtcLean.Impl.ISA.X86.Chain.SequenceLoop
