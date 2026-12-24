import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.StackHeld

/-!
  # The array that btcd's getStack returns on RV64

  This record describes a new array with a copy of the stack headers. It
  contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The array at `q` is new and holds the `n` headers at `data`. A routine
with the stack area `a` made it on the way from `m` to `heap`. -/
structure New (p : Permissions) (H : GoHeap) (a : StackArea) (data : Word) (n : Nat)
    (m heap : Memory) (q : Word) : Prop where
  /-- The array can be read and is aligned. -/
  read : Span p.readable q (24 * n) ∧ q.toNat % 8 = 0
  /-- The array can be written. -/
  write : Span p.writable q (24 * n)
  /-- It was free. -/
  fresh : ∀ i, i < 24 * n → ¬H.live m (q + word i)
  /-- It is now in use. -/
  live : ∀ i, i < 24 * n → H.live heap (q + word i)
  /-- All other memory in use is unchanged. -/
  step : StackArea.Step H a (H.charge (24 * n)) m heap
  /-- It holds the headers. -/
  copied : ∀ j, j < n → ∀ x ∈ [(0 : Word), 8, 16],
    readLE heap (q + word (24 * j) + x) 8 = readLE m (data + word (24 * j) + x) 8
  /-- The word at the stack pointer, the caller's return address, is unchanged. -/
  link : readLE heap a.sp 8 = readLE m a.sp 8

end BtcLean.Impl.ISA.RV64.SavedStack
