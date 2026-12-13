import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.Barrier
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.RV64.Window
import BtcLean.Impl.Btcd.RiscV.WriteBarrier

/-!
  # Go write-barrier reservations on RV64

  The linked two- and three-word stubs supply the byte count in
  x24 and jump to the same helper. A request fitting in the buffer
  returns directly. The slow branch must flush the buffer first.

  Checked claims:
  * Both entry stubs reach the pinned helper with their exact sizes.
  * The complete reservation routine decodes through its final jump.
  * With sufficient space the helper advances the cursor and returns
    its previous value. Only the cursor and stack saves change in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Barrier

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.WriteBarrier hiding capacityRegs
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Barrier (Buffer fits)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

/-- All 72 instructions in the shared routine decode. Of these,
60 are compressed. Each entry stub has two instructions. -/
theorem boundaries :
    decodeCounts btcdRV64GCWriteBarrier 0 84 = some (72, 60) ∧
    decodeCounts btcdRV64GCWriteBarrier2 0 3 = some (2, 1) ∧
    decodeCounts btcdRV64GCWriteBarrier3 0 3 = some (2, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← countSuffix_eq (by decide) _ _ (by decide)] <;> decide +kernel

variable {r : Nat → Word} {m : Memory}

/-- The two-word stub requests 16 bytes from the shared routine. -/
theorem enterTwo (mapped : Mapped btcdRV64GCWriteBarrier2Base btcdRV64GCWriteBarrier2 m) :
    Reaches ⟨btcdRV64GCWriteBarrier2Base, r, m⟩
      ⟨btcdRV64GCWriteBarrierBase, put r 24 16, m⟩ := by
  suffices path : Arrives ⟨btcdRV64GCWriteBarrier2Base + 0#64, r, m⟩
      (fun t => t = ⟨btcdRV64GCWriteBarrierBase, put r 24 16, m⟩) by
    obtain ⟨_, steps, rfl⟩ := path
    exact steps
  rv_block mapped
  exact ⟨_, .refl, rfl⟩

/-- The three-word stub requests 24 bytes from the shared routine. -/
theorem enterThree (mapped : Mapped btcdRV64GCWriteBarrier3Base btcdRV64GCWriteBarrier3 m) :
    Reaches ⟨btcdRV64GCWriteBarrier3Base, r, m⟩
      ⟨btcdRV64GCWriteBarrierBase, put r 24 24, m⟩ := by
  suffices path : Arrives ⟨btcdRV64GCWriteBarrier3Base + 0#64, r, m⟩
      (fun t => t = ⟨btcdRV64GCWriteBarrierBase, put r 24 24, m⟩) by
    obtain ⟨_, steps, rfl⟩ := path
    exact steps
  rv_block mapped
  exact ⟨_, .refl, rfl⟩

variable {machine p start limit : Word}

/-- The capacity comparison sees the sum of the cursor and the
original byte request in x11 and the exclusive limit in x31. -/
def capacityRegs (r : Nat → Word) (p start limit : Word) : Nat → Word :=
  put (put (put (put r 2 (frame (r 2))) 10 p) 11 (start + r 24)) 31 limit

private theorem cursor (p : Word) : 0x2000 + (p + 0x550) = p + 0x2550 := by
  rw [← BitVec.add_assoc, BitVec.add_comm 0x2000, BitVec.add_assoc]
  rfl

private theorem ending (p : Word) : 0x2000 + (p + 0x558) = p + 0x2558 := by
  rw [← BitVec.add_assoc, BitVec.add_comm 0x2000, BitVec.add_assoc]
  rfl

/-- From the mapped entry the helper reads the current processor's
buffer bounds and reaches its unsigned capacity test. -/
theorem capacity (mapped : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier m)
    (textSafe : DisjointRead (frame (r 2)) 216 btcdRV64GCWriteBarrierBase
      btcdRV64GCWriteBarrier.size)
    (buf : Buffer m (frame (r 2)) 216 (r 27) machine p start limit) :
    Reaches ⟨btcdRV64GCWriteBarrierBase, r, m⟩
      ⟨btcdRV64GCWriteBarrierBase + 38, capacityRegs r p start limit, saved r m⟩ := by
  suffices arrived : Arrives ⟨btcdRV64GCWriteBarrierBase, r, m⟩ (fun t =>
      t = ⟨btcdRV64GCWriteBarrierBase + 38, capacityRegs r p start limit, saved r m⟩) by
    obtain ⟨_, path, rfl⟩ := arrived
    exact path
  have m1 := mapped.afterStore 8 (r 1) (saveBase textSafe)
  have m2 := m1.afterStore 8 (r 10) (textSafe.storeField 192 8 (by decide))
  have m3 : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier (saved r m) :=
    m2.afterStore 8 (r 11) (textSafe.storeField 200 8 (by decide))
  have fields := buf.saved (heap := saved r m) (fun _ _ safe => readSaved safe m)
  rv_block mapped
  rv_block m1
  change Arrives ⟨_, _, store64 (store64 m (frame (r 2)) (r 1)) (frame (r 2)) (r 1)⟩ _
  rw [store64_twice]
  rv_block m1
  rw [← BitVec.add_assoc (r 2)]
  rv_block m2
  rw [← BitVec.add_assoc (r 2)]
  rv_block m3 38
  rw [fields.thread, fields.proc, cursor, fields.next, ending, fields.stop]
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp (config := { decide := true }) only [capacityRegs, frame, put_apply, ↓reduceIte]
  grind only

-- Keep the register restores independent of how the caller built the heap.
private theorem restore (s : Nat → Word) (m : Memory) (ra a0 a1 sp : Word)
    (hm : Text.Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier m)
    (a0Out : readLE m (s 2 + 192) 8 = a0) (a1Out : readLE m (s 2 + 200) 8 = a1)
    (raOut : readLE m (s 2) 8 = ra) (aligned : ra &&& ~~~1 = ra) (reset : s 2 + 216 = sp) :
    Finishes ⟨btcdRV64GCWriteBarrierBase + 50, s, m⟩ (fun t => t.pc = ra ∧ t.mem = m ∧
      t.regs = put (put (put (put (put s 24 (s 11 - s 24)) 10 a0) 11 a1) 1 ra) 2 sp) := by
  -- Cut after restoring the arguments, before loading the saved return PC.
  rv_block hm 58
  rw [a0Out, a1Out]
  rv_block hm
  rw [raOut, reset, aligned]
  exact ⟨rfl, trivial, rfl⟩

/-- These are the three saved words
required by the epilogue. -/
def Slots (r : Nat → Word) (ra : Word) (heap : Memory) : Prop :=
  readLE heap (frame (r 2)) 8 = ra ∧
  readLE heap (frame (r 2) + 192) 8 = r 10 ∧
  readLE heap (frame (r 2) + 200) 8 = r 11

/-- A fitting request at the comparison advances the buffer and
returns the saved caller. The same block follows a successful flush. -/
theorem finish {ra : Word}
    (m3 : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier m)
    (cursorCode : Apart (p + 0x2550) btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier.size)
    (nextSafe : DisjointRead (frame (r 2)) 216 (p + 0x2550) 8)
    (slots : Slots r ra m)
    (room : start.toNat + (r 24).toNat ≤ limit.toNat)
    (aligned : ra &&& ~~~1 = ra) :
    Finishes ⟨btcdRV64GCWriteBarrierBase + 38, capacityRegs r p start limit, m⟩ (fun t =>
      t.pc = ra ∧ t.mem = store64 m (p + 0x2550) (start + r 24) ∧
      t.regs = put (put (put r 1 ra) 24 start) 31 (0x2000 + p)) := by
  have m4 := m3.afterStore 8 (start + r 24) cursorCode
  have bound := (fits room).2
  obtain ⟨link, a0, a1⟩ := slots
  let out := store64 m (p + 0x2550) (start + r 24)
  have raOut : readLE out (frame (r 2)) 8 = ra :=
    ((saveBase nextSafe).flip.read_store _ _).trans link
  have a0Out : readLE out (frame (r 2) + 192) 8 = r 10 :=
    ((nextSafe.flip.field 192 8 (by decide)).read_store _ _).trans a0
  have a1Out : readLE out (frame (r 2) + 200) 8 = r 11 :=
    ((nextSafe.flip.field 200 8 (by decide)).read_store _ _).trans a1
  rv_block m3
  simp (config := { decide := true }) only [capacityRegs, put_apply, ↓reduceIte]
  rw [ite_eq_right (fun h => bound (of_decide_eq_true h))]
  rv_block m3
  rw [cursor]
  let regs := put (put (capacityRegs r p start limit) 31 0x2000) 31 (0x2000 + p)
  have reset : frame (r 2) + 216 = r 2 := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  obtain ⟨before, t, trace, ret, step, pc, mem, eq⟩ :=
    restore regs out ra (r 10) (r 11) (r 2) m4 a0Out a1Out raOut aligned reset
  refine ⟨before, t, trace, ret, step, pc, mem, ?_⟩
  rw [eq]
  funext i
  simp (config := { decide := true }) only [regs, capacityRegs, put_apply, ↓reduceIte,
    BitVec.add_sub_cancel]
  grind only

/-- A request fitting in the processor buffer returns normally with
the old cursor in x24. The caller recovers every other register
except the linker temporary x31. -/
theorem reserve (mapped : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier m)
    (textSafe : DisjointRead (frame (r 2)) 216 btcdRV64GCWriteBarrierBase
      btcdRV64GCWriteBarrier.size)
    (cursorCode : Apart (p + 0x2550) btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier.size)
    (buf : Buffer m (frame (r 2)) 216 (r 27) machine p start limit)
    (room : start.toNat + (r 24).toNat ≤ limit.toNat)
    (aligned : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨btcdRV64GCWriteBarrierBase, r, m⟩ (fun t => t.pc = r 1 ∧
      t.mem = store64 (saved r m) (p + 0x2550) (start + r 24) ∧
      t.regs = put (put r 24 start) 31 (0x2000 + p)) := by
  apply Finishes.prepend (capacity mapped textSafe buf)
  have ret := finish (mappedSaved r mapped textSafe) cursorCode buf.nextSafe
    (show Slots r (r 1) (saved r m) from savedWords r m) room aligned
  have same : put r 1 (r 1) = r := by
    funext i
    simp (config := { decide := true }) only [put_apply, ↓reduceIte]
    split
    · subst i
      rfl
    · rfl
  rw [same] at ret
  exact ret

end BtcLean.Impl.ISA.RV64.Barrier
