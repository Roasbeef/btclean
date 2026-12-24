import BtcLean.Impl.ISA.RV64.SavedStackCopy

/-!
  # The result of btcd's getStack on RV64

  This record describes the state after the return of getStack. It contains no
  theorem.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What Step sees when getStack returns: the new array and its length. -/
structure Result (m : Memory) (f ra q data g : Word) (n : Nat) (t : State) : Prop where
  /-- The caller's return address. -/
  pc : t.pc = ra
  /-- The caller's stack pointer. -/
  stack : t.regs 2 = f + 40
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The new slice of headers. -/
  slice : t.regs 10 = q ∧ t.regs 11 = word n ∧ t.regs 12 = word n
  /-- Only the new array changes. -/
  frame : Framed m t.mem q (24 * n)
  /-- The array holds the headers in stack order. -/
  copied : Copied m t.mem q data n n

end BtcLean.Impl.ISA.RV64.SavedStack
