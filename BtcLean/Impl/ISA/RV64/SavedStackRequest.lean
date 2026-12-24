import BtcLean.Impl.ISA.RV64.SavedStackSaved

/-!
  # The allocation that btcd's getStack asks for on RV64

  This record describes the state at the entry of makeslice. It contains no
  theorem.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The call to makeslice for `n` headers. -/
structure Request (m : Memory) (f ra st g : Word) (n : Nat) (s : State) : Prop where
  /-- The entry of makeslice. -/
  pc : s.pc = btcdRV64MakeSliceBase
  /-- The return address in getStack. -/
  link : s.regs 1 = btcdRV64GetStackBase + 56
  /-- The stack pointer. -/
  stack : s.regs 2 = f
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The element type. -/
  elem : s.regs 10 = btcdRV64ByteSliceTypeBase
  /-- The length and the capacity. -/
  size : s.regs 11 = word n ∧ s.regs 12 = word n
  /-- The frame. -/
  saved : Saved m s.mem f ra st n

end BtcLean.Impl.ISA.RV64.SavedStack
