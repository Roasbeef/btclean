import BtcLean.Impl.ISA.RV64.FlushFrame
import BtcLean.Impl.ISA.WithCalls

/-!
  # Returning from the RV64 write barrier after a flush

  Only the mapped ABI wrapper may use a response. The call path
  supplies the link, stack, goroutine and current buffer fields.
  The response resets the same processor's cursor. The capacity
  needed for a retry is a property of the original buffer.

  Checked claims:
  * When the request exceeds the remaining space but fits after
    reset, the helper flushes once and returns the start of the
    buffer. The caller recovers its registers and protected reads
    under the stated runtime contract.
-/

namespace BtcLean.Impl.ISA.RV64.Barrier

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.WriteBarrier (frame)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (Buffer Refilled Preserved preserved first)

set_option maxRecDepth 8192

/-- An external step is available only at the mapped flush wrapper. -/
def FlushCall (respond : State → Option State) (s t : State) : Prop :=
  s.pc = btcdRV64WBFlushABIBase ∧ Mapped btcdRV64WBFlushABIBase btcdRV64WBFlushABI s.mem ∧
    respond s = some t

/-- The flush returns to the actual link on the original stack,
resets the cursor and preserves the designated live bytes. -/
def Runtime (respond : State → Option State) (live : Word → Prop) (entry : State)
    (bottom g machine p start limit : Word) : Prop :=
  ∀ s, Reaches entry s → s.pc = btcdRV64WBFlushABIBase →
    Mapped btcdRV64WBFlushABIBase btcdRV64WBFlushABI s.mem →
    s.regs 2 = bottom → s.regs 27 = g → s.regs 1 = btcdRV64GCWriteBarrierBase + 118 →
    Buffer s.mem bottom 216 g machine p start limit →
    ∃ t, respond s = some t ∧ t.pc = s.regs 1 ∧
      t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧
      t.regs 3 = s.regs 3 ∧ t.regs 4 = s.regs 4 ∧
      Refilled live g machine p limit s.mem t.mem

/-- The caller receives the reserved address and the processor
cursor advances by the requested amount. -/
def Returned (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (p ptr : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 24 = ptr ∧
    (∀ i, 0 < i → i < 31 → i ≠ 24 → t.regs i = r i) ∧
    readLE t.mem (p + 0x2550) 8 = ptr + r 24 ∧
    Preserved live (frame (r 2)) 216 p m t.mem

variable {r : Nat → Word} {m : Memory} {machine p start limit : Word}
  {live : Word → Prop} {respond : State → Option State}

/-- A nonwrapping request too large for the remaining space returns
the reset cursor after one mapped call, provided the original buffer
can accommodate the request after reset. -/
theorem afterFlush
    (mapped : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier m)
    (textSafe : DisjointRead (frame (r 2)) 216 btcdRV64GCWriteBarrierBase
      btcdRV64GCWriteBarrier.size)
    (cursorCode : Apart (p + 0x2550) btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier.size)
    (buf : Buffer m (frame (r 2)) 216 (r 27) machine p start limit)
    (aligned : r 1 &&& ~~~1 = r 1)
    (nowrap : start.toNat + (r 24).toNat < 2 ^ 64)
    (full : limit.toNat < start.toNat + (r 24).toNat)
    (room : (first p).toNat + (r 24).toNat ≤ limit.toNat)
    (wrapper : Mapped btcdRV64WBFlushABIBase btcdRV64WBFlushABI m)
    (safe : DisjointRead (frame (r 2)) 216 btcdRV64WBFlushABIBase btcdRV64WBFlushABI.size)
    (code : Span live btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier.size)
    (stack : Span live (frame (r 2)) 216)
    (runtime : Runtime respond live ⟨btcdRV64GCWriteBarrierBase, r, m⟩
      (frame (r 2)) (r 27) machine p start limit) :
    Run (FlushCall respond) ⟨btcdRV64GCWriteBarrierBase, r, m⟩
      (Returned live r m p (first p)) := by
  let s : State := ⟨btcdRV64WBFlushABIBase, put (capacityRegs r p start limit) 1
      (btcdRV64GCWriteBarrierBase + 118), pending r p start limit m⟩
  have path : Reaches ⟨btcdRV64GCWriteBarrierBase, r, m⟩ s :=
    flush mapped textSafe buf nowrap full
  have writes := pendingFrame r p start limit m
  have image := writes.mapped safe wrapper
  have link : s.regs 1 = btcdRV64GCWriteBarrierBase + 118 := rfl
  obtain ⟨⟨pc, t, out⟩, edge, dest, top, thread, gp, tp, refill⟩ :=
    runtime s path rfl image rfl rfl link (buf.saved writes)
  dsimp only at dest top thread gp tp refill
  rw [link] at dest
  subst pc
  change t 2 = frame (r 2) at top
  have run : Through step (FlushCall respond) ⟨btcdRV64GCWriteBarrierBase, r, m⟩
      ⟨btcdRV64GCWriteBarrierBase + 118, t, out⟩ :=
    (Through.native path).tail (.inr ⟨rfl, image, edge⟩)
  obtain ⟨intact, slots⟩ := pendingSlots stack refill.1
  have valid := refill.1.mapped code (writes.mapped textSafe mapped)
  have current := refill.buffer buf
  apply WithCalls.prepend run
  apply WithCalls.map (run_of_finishes (retry valid top thread gp tp current
    intact slots cursorCode aligned room))
  rintro u ⟨ret, memory, regs⟩
  unfold Returned
  rw [memory, regs]
  refine ⟨ret, rfl, ?_, readLE_store64 .., preserved writes refill.1 _ _⟩
  intro i pos lt notResult
  simp (config := { decide := true }) only [resumed, put_apply, ↓reduceIte]
  grind only

end BtcLean.Impl.ISA.RV64.Barrier
