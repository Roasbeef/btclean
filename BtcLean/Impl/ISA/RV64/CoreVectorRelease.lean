import BtcLean.Impl.ISA.RV64.CoreCallSite
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreWalk
import BtcLean.Impl.ISA.RV64.CoreWitnessCode

/-!
  # The release of a byte vector on RV64

  The destructor of a byte vector jumps to operator delete with the block and
  the size of the storage.

  Checked claims:
  * operator delete gets the block, its size and the return address of the
    destructor's caller.
  * Only the frame of the destructor changes, and the registers of its
    caller are as before.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead put_apply)
open BtcLean.Impl.ISA.EvalImages
open CoreSha (saved)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp cell guard vec data stop : Word} {r : Nat → Word}

/-- The entry of the destructor. -/
abbrev releaseEntry : Word := coreRV64VectorReleaseBase

/-- The table entry of the stack guard, relative to the function. -/
theorem releaseGuard : releaseEntry + 12752698#64 = guardSlot := by decide

/-- The destructor passes the block to operator delete. -/
theorem releaseVector (linked : Linked p m) (room : Room p 0 32 0 sp) (top : r 2 = sp + 32#64)
    (obj : r 10 = vec) (seen : GuardSeen p m (sp - BitVec.ofNat 64 0) (0 + 32) cell guard)
    (read : Span p.readable vec 24) (even : vec.toNat % 8 = 0) (away : Apart (sp, 32) (vec, 24))
    (first : readLE m vec 8 = data) (last : readLE m (vec + 16#64) 8 = stop) (some : data ≠ 0) :
    CheckedArrives p ⟨releaseEntry, r, m⟩ fun t =>
      t.pc = (HeapService.delete).base ∧ t.regs 1 = r 1 ∧ t.regs 2 = sp + 32#64 ∧
      t.regs 10 = data ∧ t.regs 11 = stop - data ∧ (∀ j ∈ saved, t.regs j = r j) ∧
      Changes (spots sp [(0#64, 32)]) m t.mem := by
  have ex := (linked .release).2
  replace linked := (linked .release).1
  simp only [Code.base, Code.image] at linked ex
  have s1 := seen.slotRead
  have s2 := seen.read
  have a0 := first_access read even 8 (by decide) (by decide)
  have a16 := field_access read even 16#64 8 (by decide) (by decide)
  have g16 : DisjointRead (sp - BitVec.ofNat 64 0) (0 + 32) (vec + 16#64) 8 := by
    rw [BitVec.sub_zero]
    exact (away.mono_right (.at_ (s := (vec, 24)) 16#64 8 (by simp))).reads
  have null : (data == 0#64) = false := beq_eq_false_iff_ne.mpr some
  rv_steps 3 linked ex room [top, obj, releaseGuard, seen.slot, seen.value, first, null,
    X86.StackReads.foreign seen.gap, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex room [seen.value, X86.StackReads.foreign seen.gap, bne, BitVec.xor_self,
    beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex room [last, X86.StackReads.foreign g16]
  exact ⟨_, .refl, by dsimp only [HeapService.base]; decide, rfl, rfl, rfl,
    rfl, by simp [saved, put_apply], by rv_spots⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
