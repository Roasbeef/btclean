import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The return of a Go function on x86-64

  Go functions save the frame pointer RBP for their caller. R14 has the
  goroutine and XMM15 is zero at every call. The other registers are open. A
  function may also have grown the heap, so its effect is no list of ranges.
  It leaves alone the bytes in use, except for the ranges that the caller gave
  it.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open Wide

/-- The function entered in `s` has returned. It may have written the ranges
`rs` and taken `cost` from the heap. The registers and the memory satisfy
`out`. -/
structure Returned (G : Program) (s : State) (rs : List (Word × Nat)) (cost : Nat)
    (out : (Nat → Word) → Memory → Prop) (t : State) : Prop where
  /-- The caller continues. -/
  at_ : t.pc = readLE s.mem (s.regs 4) 8
  /-- The return address is popped. -/
  top : t.regs 4 = s.regs 4 + 8#64
  /-- The frame pointer, the goroutine and the zero register are the same. -/
  same : Keeps savedGo t.regs s.regs
  /-- The direction flag is clear. -/
  forward : Forward t.regs
  /-- The thread base is the same. -/
  tls : t.fsBase = s.fsBase
  /-- Bytes in use stay in use. -/
  live : ∀ x, G.heap.live s.mem x → G.heap.live t.mem x
  /-- The heap has shrunk by at most the cost. -/
  room : G.heap.room s.mem ≤ G.heap.room t.mem + cost
  /-- The records are in order. -/
  tidy : G.tidy t.mem
  /-- All other bytes in use are unchanged. -/
  kept : ∀ x, G.heap.Safe (s.regs 4) s.mem x → Outside rs x → t.mem x = s.mem x
  /-- The result. -/
  out : out t.regs t.mem

end BtcLean.Impl.ISA.X86.Go
