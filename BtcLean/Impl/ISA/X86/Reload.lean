import BtcLean.Impl.ISA.X86.Flush

/-!
  # x86-64 register reload after the barrier flush

  The wrapper can change the registers that the caller saved.
  Use only the stack contents and the instructions after the call
  to recover those values before the reservation is retried.

  Checked claims:
  * If the flush preserves the slow-path spill area and restores
    the stack pointer, the linked reloads restore all 12 values
    and reach the first buffer lookup without a store.
-/

namespace BtcLean.Impl.ISA.X86.Barrier

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 8192

variable {r s : Nat → Word} {m heap : Memory} {fs : Word}

/-- The flush response must preserve the words written by the slow path. -/
def Intact (r : Nat → Word) (m heap : Memory) : Prop :=
  ∀ off : Word, off.toNat < 96 → off.toNat % 8 = 0 →
    readLE heap (r 4 + off) 8 = readLE (spills r m) (r 4 + off) 8

private theorem load (live : Intact r m heap) (off : Word)
    (hi : off.toNat < 96) (aligned : off.toNat % 8 = 0) :
    readLE heap (r 4 + off) 8 = (words r)[off.toNat / 8]'(by
      change off.toNat / 8 < 12
      omega) := by
  rw [live off hi aligned]
  exact Spill.slot (r 4) 0 m (words r) (by
    change 8 * 12 ≤ 2 ^ 64
    decide) off (Nat.zero_le _) aligned hi

/-- The reloaded registers come from the spill image and all others
retain their values at the flush return site. -/
def reloaded (r s : Nat → Word) (i : Nat) : Word :=
  if i < 4 ∨ (5 ≤ i ∧ i ≤ 11) ∨ i = 15 then r i else s i

private theorem zeroLeft (a : Word) : 0 + a = a := BitVec.zero_add _

/-- The 12 saves determine the 12 reloads. The jump returns to
the buffer lookup with unchanged memory. -/
theorem reload (f : Flags)
    (mapped : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier heap)
    (stack : s 4 = r 4) (live : Intact r m heap) :
    Reaches ⟨btcdAMD64GCWriteBarrierBase + 141, s, f, heap, fs⟩
      ⟨btcdAMD64GCWriteBarrierBase + 18, reloaded r s, f, heap, fs⟩ := by
  suffices path : Arrives ⟨btcdAMD64GCWriteBarrierBase + 141, s, f, heap, fs⟩
      (fun t => t = ⟨btcdAMD64GCWriteBarrierBase + 18, reloaded r s, f, heap, fs⟩) by
    obtain ⟨_, steps, rfl⟩ := path
    exact steps
  x86_block mapped
  simp (disch := decide) only [zeroLeft, stack, load live]
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp only [put_apply]
  iterate 12
    refine ite_eq_iff'.mpr ⟨?_, ?_⟩
    · intro eq
      subst i
      rfl
    intro skip
  rw [reloaded, ite_eq_right (by omega)]

end BtcLean.Impl.ISA.X86.Barrier
