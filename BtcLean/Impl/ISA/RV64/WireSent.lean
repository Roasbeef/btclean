import BtcLean.Impl.ISA.RV64.WireBench

/-!
  # The result of a serializer routine without a caller's buffer on RV64

  The routines around the wire writers get their buffers from the runtime.
  Their callers see only the object behind the writer change.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state `t` after the call in the state `s` returned. The writer holds
`msg`, and the routine used `n` spill bytes. -/
structure Sent (p : Permissions) (H : GoHeap) (S : Spot) (n cost : Nat) (msg : List UInt8)
    (s t : State) : Prop where
  /-- Execution is at the return link, with the caller's stack pointer and
  goroutine. -/
  back : t.pc = s.regs 1 ∧ t.regs 2 = S.sp ∧ t.regs 27 = S.g
  /-- The error is nil. -/
  ok : t.regs 10 = 0
  /-- The writer holds the message. -/
  took : S.port.Took p H msg s.mem t.mem
  /-- Only the object and the spill slots change, and at most the cost is taken
  from the heap. -/
  effect : GoEffect p writerAssert H S.sp (S.port.parts s.mem ++ [(S.sp + 8, n)]) cost s.mem t.mem

/-- After the return, the caller sees only the object behind the writer and the
spill slots. -/
theorem Bench.finish {p : Permissions} {H : GoHeap} {S : Spot} {k n top cost : Nat} {link : Word}
    {msg out : List UInt8} {s t : State} (line : Line p H S top msg s.mem)
    (h : Bench p H (S.push k) k n [] link s.mem cost out t.mem) (deep : k ≤ S.depth)
    (back : t.pc = s.regs 1 ∧ t.regs 2 = S.sp ∧ t.regs 27 = S.g) (ok : t.regs 10 = 0) :
    Sent p H S n cost out s t := by
  have all := lift_zone (os := S.port.parts s.mem ++ []) line.frame h.effect deep
  rw [List.append_nil] at all
  exact ⟨back, ok, h.took, all⟩

/-- A larger bound on the cost also holds. -/
theorem Sent.weaken {p : Permissions} {H : GoHeap} {S : Spot} {n cost more : Nat}
    {msg : List UInt8} {s t : State} (h : Sent p H S n cost msg s t) (le : cost ≤ more) :
    Sent p H S n more msg s t := { h with effect := h.effect.weaken le }

variable {p : Permissions} {H : GoHeap} {S : Spot} {k n j cost more : Nat} {os : List (Word × Nat)}
  {link : Word} {first m : Memory} {msg out : List UInt8} {s t : State}

/-- A nested serializer writes to the writer and to the lower spill slots. -/
private theorem Sent.near (fits : 8 + j ≤ k) :
    ∀ r ∈ S.port.parts m ++ [(S.sp + 8, j)], r ∈ S.port.parts m ∨ r ∈ os ∨ S.Local k r :=
  fun r mem => by
    rcases List.mem_append.mp mem with part | mem
    · exact .inl part
    obtain rfl := List.mem_singleton.mp mem
    exact .inr (.inr ⟨8, rfl, le_rfl, fits⟩)

/-- The facts of the caller after a nested serializer. -/
theorem Bench.sent (h : Bench p H S k n os link first cost msg m) (w : Sent p H S j more out s t)
    (mem : s.mem = m) (fits : 8 + j ≤ k) :
    Bench p H S k n os link first (cost + more) out t.mem := by
  subst mem
  exact h.step w.effect (Sent.near fits) w.took

/-- The caller's words above the spill slots stay in place. -/
theorem Bench.spared (h : Bench p H S k n os link first cost msg m)
    (w : Sent p H S j more out s t) (mem : s.mem = m) {off l : Nat} (high : 8 + j ≤ off)
    (fits : off + l ≤ k + 8 + n) :
    readLE t.mem (S.sp + word off) l = readLE m (S.sp + word off) l := by
  subst mem
  refine h.slot w.effect fits fun r mem => ?_
  rcases List.mem_append.mp mem with part | mem
  · exact .inl part
  obtain rfl := List.mem_singleton.mp mem
  exact .inr (.inr ⟨8, rfl, .inl high, by dsimp only; omega⟩)

end BtcLean.Impl.ISA.RV64.Wire
