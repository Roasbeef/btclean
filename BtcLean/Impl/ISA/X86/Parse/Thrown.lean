import BtcLean.Impl.ISA.CoreThrowImages
import BtcLean.Impl.ISA.X86.Wide.Machine

/-!
  # The end of a failed read of x86-64 Core

  A reader that refuses its input passes a new `std::ios_base::failure` to
  `__cxa_throw`. The search for the handler is outside the proof. So the last
  state of a failed run is the call of that function.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages

/-- Linked address of the type information of `std::ios_base::failure`. -/
def coreAMD64FailureType : Word := 0xfb9b58

/-- Linked address of the destructor of `std::ios_base::failure`. -/
def coreAMD64FailureEnd : Word := 0xb1de10

/-- The program is about to throw a `std::ios_base::failure`. -/
structure Thrown (t : State) : Prop where
  /-- The program is at the entry of `__cxa_throw`. -/
  at_ : t.pc = coreAMD64ThrowBase
  /-- The second argument is the type of the object. -/
  kind : t.regs 6 = coreAMD64FailureType
  /-- The third argument is its destructor. -/
  finish : t.regs 2 = coreAMD64FailureEnd

end BtcLean.Impl.ISA.X86.Parse
