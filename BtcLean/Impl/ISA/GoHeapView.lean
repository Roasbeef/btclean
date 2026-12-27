import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.Access

/-!
  # The Go runtime's records of its heap

  A routine that allocates more than once needs each new buffer to miss the
  earlier ones. The runtime knows the bytes in use from records that it keeps
  in memory. This module states what a caller may assume about those records.
  It leaves their format open.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The bytes in use and the room left, as the runtime's records give them. -/
structure GoHeap where
  /-- The addresses of the runtime's own records. -/
  records : Word → Prop
  /-- The bytes in use according to a memory's records. This covers globals,
  code, stacks and heap objects. -/
  live : Memory → Word → Prop
  /-- The number of bytes that the runtime can still hand out. -/
  room : Memory → Nat
  /-- What an allocation of a given size takes from the room. -/
  charge : Nat → Nat
  /-- The lowest address of the current goroutine's stack. -/
  floor : Nat
  /-- The records are in use. -/
  self : ∀ m x, records x → live m x
  /-- The nil address is never handed out. -/
  nil : ∀ m, live m 0
  /-- The view depends only on the records. -/
  view : ∀ m heap : Memory, (∀ x, records x → heap x = m x) →
    live heap = live m ∧ room heap = room m
  /-- The hash functions of the program set a byte of the current goroutine. The
  view of a program whose hash functions are assumed can leave this out. -/
  marks : Prop := False
  /-- The goroutine that runs the hash functions. On x86-64 one of them reads its
  address from the thread and not from a register. -/
  routine : Word → Prop := fun _ => True

namespace GoHeap

variable {H : GoHeap} {m heap out : Memory} {sp a b x : Word} {n k cost more : Nat}

end GoHeap

end BtcLean.Impl.ISA
