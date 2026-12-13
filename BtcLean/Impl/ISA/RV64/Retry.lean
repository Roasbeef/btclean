import BtcLean.Impl.ISA.RV64.Reload

/-!
  # Retrying a write-barrier reservation on RV64

  After a buffer flush the helper must reload the saved registers
  and read both bounds again. The new cursor and limit come from
  the post-call memory.

  Checked claims:
  * The linked retry computes the capacity test with the original
    request and the processor's current buffer bounds.
  * With room after the flush and the saved slots intact, the
    helper returns to the original caller and advances the cursor.
-/

namespace BtcLean.Impl.ISA.RV64.Barrier

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.WriteBarrier (frame saved)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Barrier (Buffer)

set_option maxRecDepth 8192

variable {r s : Nat → Word} {m heap : Memory} {machine p start limit old prev endPtr : Word}

/-- The working register file uses the link from the flush return
site until the epilogue restores the original link. Entries outside
x1 through x31 are immaterial to the integer machine. -/
def resumed (r s : Nat → Word) (i : Nat) : Word :=
  if i ≤ 1 ∨ 32 ≤ i then s i else r i

private theorem field (p off : Word) : 0x2000 + (p + off) = p + (0x2000 + off) := by
  rw [← BitVec.add_assoc, BitVec.add_comm 0x2000, BitVec.add_assoc]

/-- The retry loads the current bounds from memory and adds the
same byte count as the original request. -/
theorem recheck (mapped : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier heap)
    (stack : s 2 = frame (r 2)) (thread : s 27 = r 27)
    (gp : s 3 = r 3) (tp : s 4 = r 4)
    (buf : Buffer heap (frame (r 2)) 216 (r 27) machine p start limit) :
    let t := reloaded (capacityRegs r old prev endPtr) s
    Reaches ⟨btcdRV64GCWriteBarrierBase + 14, t, heap⟩
      ⟨btcdRV64GCWriteBarrierBase + 38, capacityRegs (resumed r s) p start limit, heap⟩ := by
  let t := reloaded (capacityRegs r old prev endPtr) s
  suffices path : Arrives ⟨btcdRV64GCWriteBarrierBase + 14, t, heap⟩
      (fun u => u = ⟨btcdRV64GCWriteBarrierBase + 38,
        capacityRegs (resumed r s) p start limit, heap⟩) by
    obtain ⟨_, steps, rfl⟩ := path
    exact steps
  have goroutine : t 27 = r 27 := thread
  have arg : t 24 = r 24 := rfl
  rv_block mapped 38
  rw [goroutine, buf.thread, buf.proc, field, field, arg]
  rw [show (0x2000 : Word) + 0x550 = 0x2550 by decide,
    show (0x2000 : Word) + 0x558 = 0x2558 by decide, buf.next, buf.stop]
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp (config := { decide := true }) only [t, capacityRegs, put_apply, reloaded, resumed,
    ↓reduceIte]
  grind only

/-- After a flush preserving the stack slots, if the processor has
room for this request, the original caller receives the current cursor
and the linked helper retires its return instruction. -/
theorem retry (mapped : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier heap)
    (stack : s 2 = frame (r 2)) (thread : s 27 = r 27)
    (gp : s 3 = r 3) (tp : s 4 = r 4)
    (buf : Buffer heap (frame (r 2)) 216 (r 27) machine p start limit)
    (live : Intact (capacityRegs r old prev endPtr) (saved r m) heap)
    (slots : Slots r (r 1) heap)
    (cursorCode : Apart (p + 0x2550) btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier.size)
    (aligned : r 1 &&& ~~~1 = r 1)
    (room : start.toNat + (r 24).toNat ≤ limit.toNat) :
    Finishes ⟨btcdRV64GCWriteBarrierBase + 118, s, heap⟩ (fun t =>
      t.pc = r 1 ∧
      t.mem = store64 heap (p + 0x2550) (start + r 24) ∧
      t.regs = put (put (put (resumed r s) 1 (r 1)) 24 start) 31 (0x2000 + p)) := by
  have path := (reload mapped (s := s) stack live).trans
    (recheck mapped stack thread gp tp buf)
  exact Finishes.prepend path (finish (r := resumed r s) (start := start) (ra := r 1)
    mapped cursorCode buf.nextSafe slots room aligned)

end BtcLean.Impl.ISA.RV64.Barrier
