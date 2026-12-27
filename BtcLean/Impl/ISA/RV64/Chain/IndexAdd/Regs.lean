import BtcLean.Impl.ISA.RV64.WideCall

/-!
  # The registers of `AddToBlockIndex` in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers that the body of the function does not change. The registers were `r` at
the start. -/
structure IndexRegs (cell M : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 320#64
  /-- The header. -/
  u9 : u 9 = r 11
  /-- The block manager. -/
  u18 : u 18 = M
  /-- The pointer to the best entry. -/
  u19 : u 19 = r 12
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- The table of all headers. -/
  u24 : u 24 = M + 480#64
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
