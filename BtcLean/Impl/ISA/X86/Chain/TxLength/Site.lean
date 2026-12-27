import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # A call of `SerializeTransaction` with a counting stream in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.TxLength

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller provides: a stack, a stream at RSI and a counter. -/
structure Site (p : Permissions) (counter : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  forward : Forward r
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack of the function and of the function that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 136#64, 136)
  /-- The address of the counter in the stream object. -/
  stream : Shown (reads p) 8 (r 6 + 8#64, 8)
  /-- Its value. -/
  target : readLE m (r 6 + 8#64) 8 = counter
  /-- The counter. -/
  count : Owned (reads p) (writes p) 8 (counter, 8)
  /-- The stack is new. -/
  one : Apart (r 4 - 136#64, 144) (r 6 + 8#64, 8)
  /-- The counter is not on the stack. -/
  two : Apart (r 4 - 136#64, 144) (counter, 8)
  /-- The counter is not in the stream object. -/
  three : Apart (counter, 8) (r 6 + 8#64, 8)

end BtcLean.Impl.ISA.X86.Chain.TxLength
