import BtcLean.Impl.ISA.X86.Reload

/-!
  # Retrying a write-barrier reservation on x86-64

  After a buffer flush the helper must reload the saved registers
  and read both bounds again. The new cursor and limit come from
  the post-call memory.

  Checked claims:
  * The linked retry computes the capacity test with the original
    request and the processor's current buffer bounds.
  * With room after the flush and the saved slots intact, the
    helper returns to the original caller and advances the cursor.
-/

namespace BtcLean.Impl.ISA.X86.Barrier

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Barrier (Buffer)

set_option maxRecDepth 8192

variable {r s : Nat → Word} {m heap : Memory} {machine p start limit old prev fs : Word}

/-- General registers come from the original caller. The vector
lanes keep their post-flush values. -/
def resumed (r s : Nat → Word) (i : Nat) : Word :=
  if 16 ≤ i then s i else r i

private theorem zeroLeft (a : Word) : 0 + a = a := BitVec.zero_add _

/-- The retry loads the current bounds from memory and adds the
same byte count as the original request. -/
theorem recheck (f : Flags)
    (mapped : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier heap)
    (stack : s 4 = frame (r 4)) (thread : s 14 = r 14)
    (buf : Buffer heap (frame (r 4)) 120 (r 14) machine p start limit) :
    let t := reloaded (capacityRegs r old prev) s
    Reaches ⟨btcdAMD64GCWriteBarrierBase + 18, t, f, heap, fs⟩
      ⟨btcdAMD64GCWriteBarrierBase + 46, capacityRegs (resumed r s) p start,
        .compare true (start + r 11) limit, heap, fs⟩ := by
  let t := reloaded (capacityRegs r old prev) s
  suffices path : Arrives ⟨btcdAMD64GCWriteBarrierBase + 18, t, f, heap, fs⟩
      (fun u => u = ⟨btcdAMD64GCWriteBarrierBase + 46, capacityRegs (resumed r s) p start,
        .compare true (start + r 11) limit, heap, fs⟩) by
    obtain ⟨_, steps, rfl⟩ := path
    exact steps
  have goroutine : t 14 = r 14 := thread
  have arg : t 11 = r 11 := rfl
  x86_block mapped 46
  simp only [zeroLeft, goroutine, buf.thread, buf.proc, buf.next, buf.stop, arg]
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp (config := { decide := true }) only [t, capacityRegs, put_apply, reloaded, resumed,
    ↓reduceIte]
  grind only

/-- After a flush preserving the stack slots, if the processor has
room for this request, the original caller receives the current cursor
and the linked helper retires its return instruction. -/
theorem retry (f : Flags)
    (mapped : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier heap)
    (stack : s 4 = frame (r 4)) (thread : s 14 = r 14)
    (buf : Buffer heap (frame (r 4)) 120 (r 14) machine p start limit)
    (live : Intact (capacityRegs r old prev) (saved r m) heap)
    (slots : Slots r (readLE m (r 4) 8) heap)
    (cursorCode : Apart (p + 0x2550) btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier.size)
    (slot : Apart (p + 0x2550) (r 4) 8)
    (room : start.toNat + (r 11).toNat ≤ limit.toNat) :
    Finishes ⟨btcdAMD64GCWriteBarrierBase + 141, s, f, heap, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧
      t.mem = store64 heap (p + 0x2550) (start + r 11) ∧
      t.regs = put (put (resumed r s) 11 start) 4 (r 4 + 8)) := by
  have path := (reload (fs := fs) f mapped (s := s) stack live).trans
    (recheck f mapped stack thread buf)
  obtain ⟨before, after, suffix, last, step, ok⟩ :=
    finish (fs := fs) (r := resumed r s) (start := start)
      (ra := readLE m (r 4) 8) mapped cursorCode buf.nextSafe slots slot room
  exact ⟨before, after, path.trans suffix, last, step, ok⟩

end BtcLean.Impl.ISA.X86.Barrier
