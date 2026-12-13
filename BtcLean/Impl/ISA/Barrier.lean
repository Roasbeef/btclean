import BtcLean.Impl.ISA.Initial

/-!
  # Per-processor write-barrier buffer in both Go binaries

  Go finds the current processor through the running goroutine and
  its machine. Both pinned builds place the cursor and exclusive end
  at the same byte offsets. The reservation helper may save registers
  on its own stack before reading those fields.

  Checked claims:
  * Saving registers in a separate frame leaves the pointer chain and
    both buffer bounds intact.
  * A request fitting in the remaining space passes the unsigned
    capacity test, including a request that fills the buffer exactly.
-/

namespace BtcLean.Impl.ISA.Barrier

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

/-- The current goroutine, machine, processor and buffer fields are
linked in memory and outside the helper's local stack frame. -/
structure Buffer (m : Memory) (sp : Word) (size : Nat) (g machine p start limit : Word) : Prop where
  /-- The goroutine points to its machine. -/
  thread : readLE m (g + 48) 8 = machine
  /-- The machine points to its processor. -/
  proc : readLE m (machine + 208) 8 = p
  /-- The cursor holds the next free address. -/
  next : readLE m (p + 0x2550) 8 = start
  /-- The end pointer is exclusive. -/
  stop : readLE m (p + 0x2558) 8 = limit
  /-- The frame avoids the machine pointer. -/
  threadSafe : DisjointRead sp size (g + 48) 8
  /-- The frame avoids the processor pointer. -/
  procSafe : DisjointRead sp size (machine + 208) 8
  /-- The frame avoids the cursor. -/
  nextSafe : DisjointRead sp size (p + 0x2550) 8
  /-- The frame avoids the limit. -/
  stopSafe : DisjointRead sp size (p + 0x2558) 8

/-- A separate stack frame preserves the pointer chain and both bounds. -/
theorem Buffer.saved {m heap : Memory} {sp g machine p start limit : Word} {size : Nat}
    (buf : Buffer m sp size g machine p start limit) (frame : Framed m heap sp size) :
    Buffer heap sp size g machine p start limit :=
  ⟨(frame _ _ buf.threadSafe).trans buf.thread, (frame _ _ buf.procSafe).trans buf.proc,
    (frame _ _ buf.nextSafe).trans buf.next, (frame _ _ buf.stopSafe).trans buf.stop,
    buf.threadSafe, buf.procSafe, buf.nextSafe, buf.stopSafe⟩

/-- A fitting reservation cannot wrap around or exceed the exclusive limit. -/
theorem fits {start request limit : Word}
    (room : start.toNat + request.toNat ≤ limit.toNat) :
    (start + request).toNat = start.toNat + request.toNat ∧
      ¬limit.toNat < (start + request).toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (lt_of_le_of_lt room limit.isLt)]
  exact ⟨rfl, Nat.not_lt.mpr room⟩

end BtcLean.Impl.ISA.Barrier
