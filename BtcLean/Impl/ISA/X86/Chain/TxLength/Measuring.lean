import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The frame of Core's size computation on x86-64

  `SerializeTransaction` writes to a stream that only counts. Its parts add
  the sizes of the inputs, the outputs and the witness stacks. Between them the
  function keeps the same frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain.TxLength

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The frame of the function. The counter has the value `w`. -/
structure Measuring (p : Permissions) (counter fs : Word) (r : Nat → Word) (m : Memory) (w : Word)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 104#64
  /-- The address of the counter. -/
  u3 : u 3 = counter
  /-- The direction flag is clear. -/
  forward : Forward u
  /-- The stream object. -/
  stream : readLE heap (r 4 - 104#64) 8 = r 6
  /-- The caller's RBX. -/
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  /-- The caller's RBP. -/
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  /-- The caller's R12. -/
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  /-- The caller's R13. -/
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  /-- The caller's R14. -/
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  /-- The caller's R15. -/
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8
  /-- The current size. -/
  total : readLE heap counter 8 = w
  /-- Everything else is unchanged. -/
  changes : Changes [(counter, 8), (r 4 - 136#64, 136)] m heap

end BtcLean.Impl.ISA.X86.Chain.TxLength
