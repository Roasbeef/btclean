import BtcLean.Impl.ISA.GoOwned

/-!
  # Objects that a routine only reads on Go

  Checked claims:
  * A fresh allocation outlives the frame of the routine and holds no input.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An object of `n` bytes at `o` that the routine reads. -/
structure GoKept (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (o : Word)
    (n : Nat) (m : Memory) : Prop where
  /-- It can be read. -/
  read : Span p.readable o n
  /-- A runtime call leaves it alone. -/
  safe : Span (H.Safe a.sp m) o n
  /-- It lies outside the stack area. -/
  off : Span a.Off o n
  /-- It holds no input. -/
  apart : ∀ x, I x → n ≤ (x - o).toNat

/-- A fresh allocation, whether or not it can be written. -/
theorem GoKept.fresh {p : Permissions} {H : GoHeap} {a : StackArea} {g o : Word}
    {I : Word → Prop} {start m heap : Memory} {n : Nat} (f : GoFrame p H a g I start m)
    (read : Span p.readable o n) (free : ∀ i, i < n → ¬H.live m (o + word i))
    (live : ∀ i, i < n → H.live heap (o + word i)) : GoKept p H a I o n heap where
  read := read
  safe := ⟨read.1, fun i hi => GoHeap.fresh_safe f.used.whole (free i hi) (live i hi)⟩
  off := ⟨read.1, fun i hi => f.used.free_off f.held (free i hi)⟩
  apart x mem := by
    by_contra! inside
    have bad := free _ inside
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      at bad
    exact bad (f.safe x mem).live

end BtcLean.Impl.ISA
