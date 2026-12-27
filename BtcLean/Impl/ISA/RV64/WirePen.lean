import BtcLean.Impl.ISA.RV64.WireLine

/-!
  # The state behind btcd's wire writers on RV64

  A wire writer also has a buffer of eight bytes. It copies integers there
  before it passes them to the Write method.

  Checked claims:
  * A nested call gets the same facts for its own frame.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The facts at a memory `m` after the bytes `msg`. The routine may use `top`
bytes above its stack pointer. -/
structure Pen (p : Permissions) (H : GoHeap) (S : Spot) (top : Nat) (msg : List UInt8)
    (m : Memory) : Prop extends Line p H S top msg m where
  /-- The buffer belongs to the writers. -/
  buf : GoOwned p H (S.area top) S.I S.b 8 m
  /-- The buffer is aligned. -/
  lined : S.b.toNat % 8 = 0
  /-- The buffer does not meet the ranges behind the writer. -/
  gap : ∀ r ∈ S.port.parts m, DisjointRead S.b 8 r.1 r.2

variable {p : Permissions} {H : GoHeap} {S : Spot} {top k n : Nat} {msg : List UInt8} {m : Memory}

/-- The same facts with fewer bytes above the stack pointer. -/
theorem Pen.less (h : Pen p H S top msg m) (le : n ≤ top) : Pen p H S n msg m where
  toLine := h.toLine.less le
  buf := h.buf.enter h.frame le_rfl le
  lined := h.lined
  gap := h.gap

/-- The facts for a frame of `k` bytes. -/
theorem Pen.push (h : Pen p H S top msg m) (deep : k ≤ S.depth) (even : k % 8 = 0)
    (fits : n ≤ k + top) : Pen p H (S.push k) n msg m where
  toLine := h.toLine.push deep even fits
  buf := h.buf.callee h.frame (by change k + (S.depth - k) ≤ S.depth; omega) fits
  lined := h.lined
  gap := h.gap

end BtcLean.Impl.ISA.RV64.Wire
