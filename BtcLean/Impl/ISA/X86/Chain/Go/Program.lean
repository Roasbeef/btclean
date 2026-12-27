import BtcLean.Impl.ISA.RV64.Chain.Go.Now
import BtcLean.Impl.ISA.X86.Wide.Call

/-!
  # The surroundings of a Go function on x86-64

  The heap, the stack of the goroutine and the inputs of a run are the same
  notions on both machines. Their module for RV64 is
  [`Go/Now`](../../../RV64/Chain/Go/Now.lean). The definition `Program.base`
  gives the x86-64 program the form that it expects. Its permissions include
  the check that an address is canonical. Its library is empty because these
  notions do not depend on one.

  The stack pointer in these notions is the one at the entry of a callee. It
  points to the return address. A function with a frame of `n` bytes therefore
  runs with the frame of `n + 8` bytes that includes the return address of its
  next callee.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

/-- The parts of a Go program that no function changes. -/
structure Program where
  /-- The permissions of the memory. -/
  p : Permissions
  /-- The functions that are not part of the proof. -/
  lib : Library
  /-- The view of the heap that the runtime has. -/
  heap : GoHeap
  /-- The address of the goroutine. R14 always has this value. -/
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
  keep : ∀ s t, lib.ready s → lib.reply s t → RV64.Wide.Frozen (user p) s.mem t.mem
  /-- The stack has canonical addresses. -/
  top_le : top ≤ 2 ^ 47
  /-- The program may use the stack. -/
  stack : ∀ x : Word, heap.floor ≤ x.toNat → x.toNat < top → p.readable x ∧ p.writable x
  /-- The records are not on the stack. -/
  records_off : ∀ x, heap.records x → x.toNat < heap.floor ∨ top ≤ x.toNat

/-- The program in the form that the notions for the heap and the stack use. -/
abbrev Program.base (G : Program) : RV64.Go.Program where
  p := ⟨G.p.executable, reads G.p, writes G.p, fun x run own => G.p.protectedCode x run own.2⟩
  lib := ⟨fun _ => False, fun _ _ => False⟩
  heap := G.heap
  thread := G.thread
  top := G.top
  deep := G.deep
  fee := G.fee
  tidy := G.tidy
  tidy_view := G.tidy_view
  keep _ _ no := no.elim
  top_le := G.top_le.trans (by decide)
  stack x low high :=
    have small : Canonical x := high.trans_le G.top_le
    ⟨⟨small, (G.stack x low high).1⟩, small, (G.stack x low high).2⟩
  records_off := G.records_off

end BtcLean.Impl.ISA.X86.Go
