import BtcLean.Impl.ISA.GoHeap
import BtcLean.Impl.ISA.RV64.WideBlock

/-!
  # The surroundings of a Go function on RV64

  A Go function runs on the stack of a goroutine and calls the runtime. The
  runtime knows the bytes in use from its own records, which `GoHeap`
  describes. This module collects what stays the same during a run of the
  program: the permissions, the library, the goroutine and its stack.

  The number `deep` is the stack that any function of the library needs, and
  `fee` bounds what a call of the library takes from the heap in addition to
  the size of the objects that it returns.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The parts of a Go program that no function changes. -/
structure Program where
  /-- The permissions of the memory. -/
  p : Permissions
  /-- The functions that are not part of the proof. -/
  lib : Library
  /-- The view of the heap that the runtime has. -/
  heap : GoHeap
  /-- The address of the goroutine. Register 27 always has this value. -/
  thread : Word
  /-- The end of the stack. -/
  top : Nat
  /-- The stack that a function of the library needs. -/
  deep : Nat
  /-- The cost of a call of the library besides the size of its result. -/
  fee : Nat
  /-- What the library assumes about its records. -/
  tidy : Memory → Prop
  /-- This depends on the records only. -/
  tidy_view : ∀ m m' : Memory, (∀ x, heap.records x → m' x = m x) → tidy m → tidy m'
  /-- The library changes writable bytes only. -/
  keep : ∀ s t, lib.ready s → lib.reply s t → Wide.Frozen p s.mem t.mem
  /-- The stack does not wrap around. -/
  top_le : top ≤ 2 ^ 64
  /-- The program may use the stack. -/
  stack : ∀ x : Word, heap.floor ≤ x.toNat → x.toNat < top → p.readable x ∧ p.writable x
  /-- The records are not on the stack. -/
  records_off : ∀ x, heap.records x → x.toNat < heap.floor ∨ top ≤ x.toNat

end BtcLean.Impl.ISA.RV64.Go
