import BtcLean.Impl.ISA.Tape.Fold
import BtcLean.Impl.ISA.Tape.Log
import BtcLean.Impl.ISA.Tape.Part
import Std.Tactic.BVDecide

/-!
  # What a symbolic run does not know

  The functions that the code calls, the inputs and the base addresses are free in a symbolic
  run.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- What a symbolic run does not know. -/
structure World where
  /-- The functions that the code calls. -/
  calls : Calls
  /-- The inputs. The last one comes first. -/
  inputs : List Word
  /-- The base addresses. -/
  base : Nat → Word
  /-- Base 0 is the address 0. -/
  origin : base 0 = 0

end BtcLean.Impl.ISA.Tape
