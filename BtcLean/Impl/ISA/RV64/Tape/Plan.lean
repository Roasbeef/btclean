import BtcLean.Impl.ISA.RV64.Reflect.CodeNumeral
import BtcLean.Impl.ISA.Tape.Callee

/-!
  # The fixed data of a symbolic run on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.ISA.Reflect (Shape)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.Tape

/-- The fixed data of a run. -/
structure Plan where
  /-- The memory ranges. -/
  shapes : List Shape
  /-- The machine code. -/
  code : CodeNumeral
  /-- The functions that the code calls. -/
  callees : List Callee
  /-- For some branches, their address and the address where both ways meet. The number zero
  stands for the return address. -/
  joins : List (Nat × Nat)

end BtcLean.Impl.ISA.RV64.Tape
