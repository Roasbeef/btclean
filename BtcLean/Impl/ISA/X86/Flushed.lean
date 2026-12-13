import BtcLean.Impl.ISA.X86.FlushFrame
import BtcLean.Impl.ISA.WithCalls

/-!
  # Returning from the x86-64 write barrier after a flush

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

namespace BtcLean.Impl.ISA.X86.Barrier

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (Buffer Refilled Preserved preserved first)

set_option maxRecDepth 8192

/-- An external step is available only at the mapped flush wrapper. -/
def FlushCall (respond : State → Option State) (s t : State) : Prop :=
  s.pc = btcdAMD64WBFlushABIBase ∧ Mapped btcdAMD64WBFlushABIBase btcdAMD64WBFlushABI s.mem ∧
    respond s = some t

/-- The flush returns to the actual link on the original stack,
resets the cursor and preserves the designated live bytes. -/
def Runtime (respond : State → Option State) (live : Word → Prop) (entry : State)
    (bottom g machine p start limit : Word) : Prop :=
  ∀ s, Reaches entry s → s.pc = btcdAMD64WBFlushABIBase →
    Mapped btcdAMD64WBFlushABIBase btcdAMD64WBFlushABI s.mem →
    s.regs 4 = bottom → s.regs 14 = g →
    readLE s.mem (s.regs 4) 8 = btcdAMD64GCWriteBarrierBase + 141 →
    Buffer s.mem bottom 128 g machine p start limit →
    ∃ t, respond s = some t ∧ t.pc = readLE s.mem (s.regs 4) 8 ∧
      t.regs 4 = s.regs 4 + 8 ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      Refilled live g machine p limit s.mem t.mem

/-- The caller receives the reserved address and the processor
cursor advances by the requested amount. -/
def Returned (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (p ptr fs : Word) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 + 8 ∧ t.regs 11 = ptr ∧
    t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
    (∀ i, i < 16 → i ≠ 4 → i ≠ 11 → t.regs i = r i) ∧
    readLE t.mem (p + 0x2550) 8 = ptr + r 11 ∧
    Preserved live (frame (r 4) - 8) 128 p m t.mem

variable {r : Nat → Word} {m : Memory} {machine p start limit fs : Word}
  {live : Word → Prop} {respond : State → Option State}

/-- A nonwrapping request too large for the remaining space returns
the reset cursor after one mapped call, provided the original buffer
can accommodate the request after reset. -/
theorem afterFlush (f : Flags)
    (mapped : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier m)
    (textSafe : DisjointRead (frame (r 4) - 8) 128 btcdAMD64GCWriteBarrierBase
      btcdAMD64GCWriteBarrier.size)
    (cursorCode : Apart (p + 0x2550) btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier.size)
    (buf : Buffer m (frame (r 4) - 8) 128 (r 14) machine p start limit)
    (slot : Apart (p + 0x2550) (r 4) 8)
    (nowrap : start.toNat + (r 11).toNat < 2 ^ 64)
    (full : limit.toNat < start.toNat + (r 11).toNat)
    (room : (first p).toNat + (r 11).toNat ≤ limit.toNat)
    (wrapper : Mapped btcdAMD64WBFlushABIBase btcdAMD64WBFlushABI m)
    (safe : DisjointRead (frame (r 4) - 8) 128 btcdAMD64WBFlushABIBase btcdAMD64WBFlushABI.size)
    (code : Span live btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier.size)
    (stack : Span live (frame (r 4)) 128)
    (runtime : Runtime respond live ⟨btcdAMD64GCWriteBarrierBase, r, f, m, fs⟩
      (frame (r 4) - 8) (r 14) machine p start limit) :
    Run (FlushCall respond) ⟨btcdAMD64GCWriteBarrierBase, r, f, m, fs⟩
      (Returned live r m p (first p) fs) := by
  let s : State := ⟨btcdAMD64WBFlushABIBase, put (capacityRegs r p start) 4 (frame (r 4) - 8),
      .compare true (start + r 11) limit, pending r p start m, fs⟩
  have path : Reaches ⟨btcdAMD64GCWriteBarrierBase, r, f, m, fs⟩ s :=
    flush f mapped (aboveLink textSafe) buf.above nowrap full
  have writes := pendingFrame r p start m
  have image := writes.mapped safe wrapper
  have link : readLE s.mem (s.regs 4) 8 = btcdAMD64GCWriteBarrierBase + 141 :=
    pendingLink r p start m
  obtain ⟨⟨pc, t, flags, out, segment⟩, edge, dest, top, thread, seg, lo, hi, refill⟩ :=
    runtime s path rfl image rfl rfl link (buf.saved writes)
  dsimp only at dest top thread seg lo hi refill
  rw [link] at dest
  subst pc
  change segment = fs at seg
  subst segment
  change t 4 = frame (r 4) - 8 + 8 at top
  rw [BitVec.sub_add_cancel] at top
  have run : Through step (FlushCall respond) ⟨btcdAMD64GCWriteBarrierBase, r, f, m, fs⟩
      ⟨btcdAMD64GCWriteBarrierBase + 141, t, flags, out, fs⟩ :=
    (Through.native path).tail (.inr ⟨rfl, image, edge⟩)
  obtain ⟨intact, slots⟩ := pendingSlots stack refill.1
  have valid := refill.1.mapped code (writes.mapped textSafe mapped)
  have current := refill.buffer buf
  apply WithCalls.prepend run
  apply WithCalls.map (run_of_finishes (retry flags valid top thread current.above
    intact slots cursorCode slot room))
  rintro u ⟨ret, baseEq, memory, regs⟩
  unfold Returned
  rw [memory, regs]
  refine ⟨ret, baseEq, rfl, rfl, lo, hi, ?_, readLE_store64 .., preserved writes refill.1 _ _⟩
  intro i lt notStack notResult
  simp only [resumed, put_apply]
  grind only

end BtcLean.Impl.ISA.X86.Barrier
