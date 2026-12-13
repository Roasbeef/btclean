import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.Barrier
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.X86.Boundaries
import BtcLean.Impl.ISA.Frame

/-!
  # Go write-barrier reservations on x86-64

  The linked two- and three-word stubs supply the byte count in
  R11 and jump to the same helper. A request fitting in the buffer
  returns directly. The slow branch must flush the buffer first.

  Checked claims:
  * Both entry stubs reach the pinned helper with their exact sizes.
  * The complete reservation routine decodes through its final jump.
  * With sufficient space the helper advances the cursor and returns
    its previous value. Only the cursor and stack saves change in memory.
-/

namespace BtcLean.Impl.ISA.X86.Barrier

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Barrier (Buffer fits)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

/-- All 45 instructions decode. The two jumps stay local and the only
call reaches the pinned ABI wrapper for the buffer flush. Each stub
contains two complete instructions. -/
theorem boundaries :
    checkBranches btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier =
      some (45, [Int.ofNat btcdAMD64WBFlushABIBase.toNat]) ∧
    (sweep btcdAMD64GCWriteBarrier2 0 3).map List.length = some 2 ∧
    (sweep btcdAMD64GCWriteBarrier3 0 3).map List.length = some 2 := by
  decide +kernel

variable {r : Nat → Word} {m : Memory} {fs : Word}

/-- The two-word stub requests 16 bytes from the shared routine. -/
theorem enterTwo (f : Flags)
    (mapped : Mapped btcdAMD64GCWriteBarrier2Base btcdAMD64GCWriteBarrier2 m) :
    Reaches ⟨btcdAMD64GCWriteBarrier2Base, r, f, m, fs⟩
      ⟨btcdAMD64GCWriteBarrierBase, put r 11 16, f, m, fs⟩ := by
  suffices path : Arrives ⟨btcdAMD64GCWriteBarrier2Base + 0#64, r, f, m, fs⟩
      (fun t => t = ⟨btcdAMD64GCWriteBarrierBase, put r 11 16, f, m, fs⟩) by
    obtain ⟨_, steps, rfl⟩ := path
    exact steps
  x86_block mapped
  exact ⟨_, .refl, rfl⟩

/-- The three-word stub requests 24 bytes from the shared routine. -/
theorem enterThree (f : Flags)
    (mapped : Mapped btcdAMD64GCWriteBarrier3Base btcdAMD64GCWriteBarrier3 m) :
    Reaches ⟨btcdAMD64GCWriteBarrier3Base, r, f, m, fs⟩
      ⟨btcdAMD64GCWriteBarrierBase, put r 11 24, f, m, fs⟩ := by
  suffices path : Arrives ⟨btcdAMD64GCWriteBarrier3Base + 0#64, r, f, m, fs⟩
      (fun t => t = ⟨btcdAMD64GCWriteBarrierBase, put r 11 24, f, m, fs⟩) by
    obtain ⟨_, steps, rfl⟩ := path
    exact steps
  x86_block mapped
  exact ⟨_, .refl, rfl⟩

variable {machine p start limit : Word}

/-- RBP and the 112-byte local area lie below the caller's return address. -/
def frame (sp : Word) : Word := sp - 120

/-- The common reservation path saves RBP, R12 and R13. -/
def saved (r : Nat → Word) (m : Memory) : Memory :=
  let sp := frame (r 4)
  store64 (store64 (store64 m (sp + 112) (r 5)) (sp + 96) (r 12)) (sp + 104) (r 13)

/-- Saving these three words changes only the local frame. -/
theorem framed (r : Nat → Word) (m : Memory) :
    Framed m (saved r m) (frame (r 4)) 120 := by
  unfold saved
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- R12 holds the proposed next pointer and R13 the processor at the test. -/
def capacityRegs (r : Nat → Word) (p start : Word) : Nat → Word :=
  let sp := frame (r 4)
  put (put (put (put r 4 sp) 5 (sp + 112)) 13 p) 12 (start + r 11)

private theorem top (sp : Word) : sp - 8 = frame sp + 112 := by
  rw [frame, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The linked prologue loads the buffer cursor and compares the
proposed next pointer with the exclusive limit. -/
theorem capacity (f : Flags)
    (mapped : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier m)
    (textSafe : DisjointRead (frame (r 4)) 120 btcdAMD64GCWriteBarrierBase
      btcdAMD64GCWriteBarrier.size)
    (buf : Buffer m (frame (r 4)) 120 (r 14) machine p start limit) :
    Reaches ⟨btcdAMD64GCWriteBarrierBase, r, f, m, fs⟩
      ⟨btcdAMD64GCWriteBarrierBase + 46, capacityRegs r p start,
        .compare true (start + r 11) limit, saved r m, fs⟩ := by
  suffices path : Arrives ⟨btcdAMD64GCWriteBarrierBase + 0#64, r, f, m, fs⟩
      (fun t => t = ⟨btcdAMD64GCWriteBarrierBase + 46, capacityRegs r p start,
        .compare true (start + r 11) limit, saved r m, fs⟩) by
    obtain ⟨_, steps, rfl⟩ := path
    exact steps
  have m1 := mapped_store (off := 112) (n := 8) (v := r 5) textSafe (by decide) mapped
  have m2 := mapped_store (off := 96) (n := 8) (v := r 12) textSafe (by decide) m1
  have m3 := (framed r m).mapped textSafe mapped
  have fields := buf.saved (framed r m)
  x86_block mapped
  rw [top]
  x86_block m1
  simp only [zeroAdd, BitVec.add_sub_cancel]
  x86_block m2
  simp only [zeroAdd]
  x86_block m3 46
  simp only [zeroAdd, fields.thread, fields.proc, fields.next, fields.stop]
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp only [capacityRegs, put_apply]
  grind only

/-- The condition for JA is strict unsigned comparison of the two operands. -/
theorem above (x y : Word) :
    (!(decide (x.toNat < y.toNat) || (x == y))) = decide (y.toNat < x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, decide_eq_true_eq]
  rw [Ne, ← BitVec.toNat_inj]
  omega

/-- These are the three saved words and the caller return address
required by the epilogue. -/
def Slots (r : Nat → Word) (ra : Word) (heap : Memory) : Prop :=
  readLE heap (frame (r 4) + 96) 8 = r 12 ∧
  readLE heap (frame (r 4) + 104) 8 = r 13 ∧
  readLE heap (frame (r 4) + 112) 8 = r 5 ∧ readLE heap (r 4) 8 = ra

/-- The return word lies immediately above the helper frame. -/
theorem separate (sp : Word) : DisjointRead (frame sp) 120 sp 8 := by
  have addr : frame sp + 120 = sp := BitVec.sub_add_cancel _ _
  have h := DisjointRead.atOffsets (frame sp) (dst := 0) (src := 120)
    (width := 120) (count := 8) (by decide)
  rw [show frame sp + 0 = frame sp from BitVec.add_zero _, addr] at h
  exact h

/-- The three stores leave the return word intact and save R12, R13 and RBP. -/
theorem savedSlots (r : Nat → Word) (m : Memory) :
    Slots r (readLE m (r 4) 8) (saved r m) := by
  refine ⟨?_, ?_, ?_, framed r m _ _ (separate _)⟩ <;>
    simp (disch := decide) only [saved, store64, DisjointRead.read_field,
      BtcLean.Impl.ISA.Scan.read_eight]

/-- A fitting request at the comparison advances the buffer and
returns the saved caller. The same block follows a successful flush. -/
theorem finish {ra : Word}
    (m3 : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier m)
    (cursorCode : Apart (p + 0x2550) btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier.size)
    (nextSafe : DisjointRead (frame (r 4)) 120 (p + 0x2550) 8)
    (slots : Slots r ra m)
    (slot : Apart (p + 0x2550) (r 4) 8)
    (room : start.toNat + (r 11).toNat ≤ limit.toNat) :
    Finishes ⟨btcdAMD64GCWriteBarrierBase + 46, capacityRegs r p start,
        .compare true (start + r 11) limit, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.fsBase = fs ∧ t.mem = store64 m (p + 0x2550) (start + r 11) ∧
      t.regs = put (put r 11 start) 4 (r 4 + 8)) := by
  let sp := frame (r 4)
  have stack : sp + 120 = r 4 := BitVec.sub_add_cancel _ _
  have m4 := m3.afterStore 8 (start + r 11) cursorCode
  let out := store64 m (p + 0x2550) (start + r 11)
  have back : readLE out (r 4) 8 = ra :=
    (slot.read_store _ _).trans slots.2.2.2
  have keep : ∀ {off : Word}, off.toNat + 8 ≤ 120 →
      readLE out (sp + off) 8 = readLE m (sp + off) 8 := by
    intro off fit
    have onStack := nextSafe.flip.field off.toNat 8 fit
    rw [show BitVec.ofNat 64 off.toNat = off by simp] at onStack
    exact onStack.read_store _ _
  have bound := (fits room).2
  x86_block m3
  rw [above, ite_eq_right (fun h => bound (of_decide_eq_true h))]
  x86_block m3
  simp (config := { decide := true }) only [capacityRegs, put_apply, ↓reduceIte, zeroAdd]
  x86_block m4
  simp only [zeroAdd, BitVec.add_sub_cancel, BitVec.reduceAdd]
  have pop : sp + 128#64 = r 4 + 8 := by
    rw [show 128#64 = (120 : Word) + 8 by rfl, ← BitVec.add_assoc, stack]
  rw [pop, show sp + 120#64 = r 4 from stack, back, keep (off := 96) (by decide),
    keep (off := 104) (by decide), keep (off := 112) (by decide)]
  rw [slots.1, slots.2.1, slots.2.2.1]
  refine ⟨rfl, ?_⟩
  funext i
  simp only [put_apply]
  grind only

/-- With room for the byte request in R11, the linked helper writes
the new cursor, returns the old one in R11, restores the other
registers and consumes the caller's return word. -/
theorem reserve (f : Flags)
    (mapped : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier m)
    (textSafe : DisjointRead (frame (r 4)) 120 btcdAMD64GCWriteBarrierBase
      btcdAMD64GCWriteBarrier.size)
    (cursorCode : Apart (p + 0x2550) btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier.size)
    (buf : Buffer m (frame (r 4)) 120 (r 14) machine p start limit)
    (slot : Apart (p + 0x2550) (r 4) 8)
    (room : start.toNat + (r 11).toNat ≤ limit.toNat) :
    Finishes ⟨btcdAMD64GCWriteBarrierBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧
      t.mem = store64 (saved r m) (p + 0x2550) (start + r 11) ∧
      t.regs = put (put r 11 start) 4 (r 4 + 8)) := by
  have path := capacity (fs := fs) f mapped textSafe buf
  obtain ⟨s, t, suffix, last, step, post⟩ :=
    finish (fs := fs) ((framed r m).mapped textSafe mapped) cursorCode buf.nextSafe
      (savedSlots r m) slot room
  exact ⟨s, t, path.trans suffix, last, step, post⟩

end BtcLean.Impl.ISA.X86.Barrier
