import BtcLean.Impl.ISA.RV64.WirePen

/-!
  # The return of a wire writer on RV64

  A wire writer appends its bytes and returns a nil error. It may use the
  buffer and its spill slots, and it leaves everything else alone.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV (Memory State)
open BtcLean.Impl.ISA.Wire (Sink)

/-- The state after a writer returns. The object behind it then holds `msg`. -/
structure Wrote (p : Permissions) (H : GoHeap) (S : Spot) (n cost : Nat) (msg : List UInt8)
    (s t : State) : Prop where
  /-- Execution is at the return link, with the caller's stack pointer and
  goroutine. -/
  back : t.pc = s.regs 1 ∧ t.regs 2 = S.sp ∧ t.regs 27 = S.g
  /-- The error is nil. -/
  ok : t.regs 10 = 0
  /-- The writer holds the message. -/
  took : S.port.Took p H msg s.mem t.mem
  /-- Only the listed ranges change, and at most the cost is taken from the
  heap. -/
  effect : GoEffect p writerAssert H S.sp (S.marks s.mem n) cost s.mem t.mem

/-- A higher bound for the cost. -/
theorem Wrote.weaken {p : Permissions} {H : GoHeap} {S : Spot} {n cost more : Nat}
    {msg : List UInt8} {s t : State} (h : Wrote p H S n cost msg s t) (le : cost ≤ more) :
    Wrote p H S n more msg s t := { h with effect := h.effect.weaken le }

/-- A digest takes nothing from the heap. -/
theorem Wrote.free {p : Permissions} {H : GoHeap} {S : Spot} {n k : Nat} {msg : List UInt8}
    {s t : State} (h : Wrote p H S n (k * S.kind.fee) msg s t) (plain : S.kind = .digest) :
    Wrote p H S n 0 msg s t :=
  h.weaken (by rw [Sink.free plain]; exact le_rfl)

end BtcLean.Impl.ISA.RV64.Wire
