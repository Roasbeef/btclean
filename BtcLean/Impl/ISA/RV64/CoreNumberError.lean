import BtcLean.Impl.ISA.CoreThrowImages
import BtcLean.Impl.ISA.X86.ErrorText

/-!
  # An exception object for a script number on RV64

  `scriptnum_error` adds nothing to `std::runtime_error` but its own method
  table. The layout of the text is the same as on x86-64.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open X86 (ErrorText)

/-- The object at `obj` can be thrown as a `scriptnum_error`. -/
structure NumberError {ok : Word → Prop} (H : Heap ok) (m : Memory) (obj rep : Word) (n : Nat) :
    Prop extends ErrorText H m obj rep n where
  /-- The block of the object. -/
  object : H.block m obj 16
  /-- The object is aligned. -/
  even : obj.toNat % 16 = 0
  /-- The two blocks do not overlap. -/
  apart : Apart (obj, 16) (rep, n + 25)
  /-- The method table belongs to the class. -/
  table : readLE m obj 8 = coreRV64NumberErrorTable
  /-- The text is short. -/
  small : n ≤ 1024

end BtcLean.Impl.ISA.RV64.CoreSpend
