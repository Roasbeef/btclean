import BtcLean.Impl.ISA.CoreThrowImages
import BtcLean.Impl.ISA.RV64.WideBlock

/-!
  # A read of Core on RV64 that throws

  A reader that refuses its input ends with a call of `__cxa_throw`. The
  arguments are the new object, the type `std::ios_base::failure` and the
  destructor of that type. The search for a handler starts there and stays
  outside the proof.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.EvalImages

/-- Linked address of the type information of `std::ios_base::failure`. -/
def coreRV64FailureType : Word := 0xcf9470

/-- Linked address of the destructor of `std::ios_base::failure`. -/
def coreRV64FailureEnd : Word := 0x8718cc

/-- The program is about to throw a `std::ios_base::failure`. -/
structure Thrown (t : State) : Prop where
  /-- The program is at the entry of `__cxa_throw`. -/
  at_ : t.pc = coreRV64ThrowBase
  /-- The second argument is the type of the object. -/
  kind : t.regs 11 = coreRV64FailureType
  /-- The third argument is its destructor. -/
  finish : t.regs 12 = coreRV64FailureEnd

end BtcLean.Impl.ISA.RV64.Parse
