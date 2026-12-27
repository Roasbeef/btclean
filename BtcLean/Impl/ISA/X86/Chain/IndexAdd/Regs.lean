import BtcLean.Impl.ISA.X86.Wide.Call

/-!
  # The registers of `AddToBlockIndex` in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers that the body of the function does not change. The registers were `r` at
the start. -/
structure IndexRegs (M : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 296#64
  /-- The block manager. -/
  u12 : u 12 = M
  /-- The pointer to the best entry. -/
  u14 : u 14 = r 2
  /-- The table of all headers. -/
  u15 : u 15 = M + 480#64
  /-- The direction flag is clear. -/
  forward : Forward u

end BtcLean.Impl.ISA.X86.Chain
