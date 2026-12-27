import BtcLean.Impl.ISA.RV64.Chain.Go.Now

/-!
  # The return of a Go function on RV64

  Go functions save no register for their caller. Only the stack pointer and
  the goroutine survive a call. A function may also have grown the heap, so
  its effect is no list of ranges. It leaves alone the bytes in use, except
  for the ranges that the caller gave it.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)

/-- The function entered in `s` has returned. It may have written the ranges
`rs` and taken `cost` from the heap. The registers and the memory satisfy
`out`. -/
structure Returned (G : Program) (s : State) (rs : List (Word × Nat)) (cost : Nat)
    (out : (Nat → Word) → Memory → Prop) (t : State) : Prop where
  /-- The caller continues. -/
  at_ : t.pc = s.regs 1
  /-- The stack pointer is the same. -/
  top : t.regs 2 = s.regs 2
  /-- The goroutine is the same. -/
  thread : t.regs 27 = s.regs 27
  /-- Bytes in use stay in use. -/
  live : ∀ x, G.heap.live s.mem x → G.heap.live t.mem x
  /-- The heap has shrunk by at most the cost. -/
  room : G.heap.room s.mem ≤ G.heap.room t.mem + cost
  /-- The records are in order. -/
  tidy : G.tidy t.mem
  /-- All other bytes in use are unchanged. -/
  kept : ∀ x, G.heap.Safe (s.regs 2) s.mem x → Outside rs x → t.mem x = s.mem x
  /-- The result. -/
  out : out t.regs t.mem

/-- A return with a weaker result. -/
theorem Returned.imp {G : Program} {s t : State} {rs : List (Word × Nat)} {cost : Nat}
    {out out' : (Nat → Word) → Memory → Prop} (h : Returned G s rs cost out t)
    (next : ∀ q heap, out q heap → out' q heap) : Returned G s rs cost out' t :=
  ⟨h.at_, h.top, h.thread, h.live, h.room, h.tidy, h.kept, next _ _ h.out⟩

end BtcLean.Impl.ISA.RV64.Go
