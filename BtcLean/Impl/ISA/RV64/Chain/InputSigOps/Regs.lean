import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# The registers in the loop of Core's witness count for an input

The compiler has put the script reader into `CountWitnessSigOps`. The loop goes
from token to token of the script of the input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers in the loop. -/
structure InputLoop (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 208#64
  /-- The vector for the program. -/
  u8 : u 8 = r 2 - 184#64
  /-- The witness. -/
  u9 : u 9 = r 12
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- The script of the input. -/
  u19 : u 19 = r 10
  /-- The vector for the pushed data. -/
  u20 : u 20 = r 2 - 160#64
  /-- The place of the version. -/
  u21 : u 21 = r 2 - 200#64
  /-- The largest size inside the object. -/
  u22 : u 22 = 28#64
  /-- The cursor. -/
  u23 : u 23 = r 2 - 192#64
  /-- The place of the opcode. -/
  u24 : u 24 = r 2 - 196#64
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
