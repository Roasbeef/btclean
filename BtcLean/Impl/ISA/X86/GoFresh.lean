import BtcLean.Impl.ISA.X86.GoNew

/-!
  # A new Go object on x86-64

  The allocators of the Go runtime return zeroed memory that no part of the
  program used before.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The object of `n` bytes at `o` was allocated between two memories. -/
structure Fresh (p : Permissions) (H : GoHeap) (o : Word) (n : Nat) (m heap : Memory) : Prop
    extends New p H o n m heap where
  /-- An object of whole words is aligned. -/
  lined : n % 8 = 0 → o.toNat % 8 = 0
  /-- Its bytes are zero. -/
  zero : ∀ i, i < n → heap (o + word i) = 0

end BtcLean.Impl.ISA.X86
