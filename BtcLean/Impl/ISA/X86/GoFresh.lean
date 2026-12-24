import BtcLean.Impl.ISA.GoOwned

/-!
  # A new Go object on x86-64

  The allocators of the Go runtime return zeroed memory that no part of the
  program used before.

  Checked claims:
  * The routine that asked for a new object owns it.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The object of `n` bytes at `o` was allocated between two memories. -/
structure Fresh (p : Permissions) (H : GoHeap) (o : Word) (n : Nat) (m heap : Memory) : Prop where
  /-- An object of whole words is aligned. -/
  lined : n % 8 = 0 → o.toNat % 8 = 0
  /-- It can be read. -/
  read : Span p.readable o n
  /-- It can be written. -/
  write : Span p.writable o n
  /-- It was free. -/
  free : ∀ i, i < n → ¬H.live m (o + word i)
  /-- It is now in use. -/
  live : ∀ i, i < n → H.live heap (o + word i)
  /-- Its bytes are zero. -/
  zero : ∀ i, i < n → heap (o + word i) = 0

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g o : Word} {n : Nat}
  {I : Word → Prop} {start m heap : Memory}

/-- The routine owns the new object. -/
theorem Fresh.owned (h : Fresh p H o n m heap) (f : GoFrame p H a g I start m) :
    GoOwned p H a I o n heap := .fresh f h.read h.write h.free h.live

end BtcLean.Impl.ISA.X86
