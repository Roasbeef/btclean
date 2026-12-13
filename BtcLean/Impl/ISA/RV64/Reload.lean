import BtcLean.Impl.ISA.RV64.Flush

/-!
  # RV64 register reload after the barrier flush

  The wrapper can change the registers that the caller saved.
  Use only the stack contents and the instructions after the call
  to recover those values before the reservation is retried.

  Checked claims:
  * If the flush preserves the slow-path spill area and restores
    the stack pointer, the linked reloads restore all 23 values
    and reach the first buffer lookup without a store.
-/

namespace BtcLean.Impl.ISA.RV64.Barrier

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 8192

variable {r s : Nat → Word} {m heap : Memory}

/-- The flush response must preserve the words written by the slow path. -/
def Intact (r : Nat → Word) (m heap : Memory) : Prop :=
  ∀ off : Word, 8 ≤ off.toNat → off.toNat < 192 → (off.toNat - 8) % 8 = 0 →
    readLE heap (r 2 + off) 8 = readLE (spills r m) (r 2 + off) 8

private theorem load (live : Intact r m heap) (off : Word)
    (lo : 8 ≤ off.toNat) (hi : off.toNat < 192) (aligned : (off.toNat - 8) % 8 = 0) :
    readLE heap (r 2 + off) 8 = (words r)[(off.toNat - 8) / 8]'(by
      change (off.toNat - 8) / 8 < 23
      omega) := by
  rw [live off lo hi aligned]
  exact Spill.slot (r 2) 8 m (words r) (by
    change 8 * 23 ≤ 2 ^ 64
    decide) off lo aligned hi

/-- The reloaded registers come from the spill image and all others
retain their values at the flush return site. -/
def reloaded (r s : Nat → Word) (i : Nat) : Word :=
  if (5 ≤ i ∧ i ≤ 9) ∨ (12 ≤ i ∧ i ≤ 26) ∨ (28 ≤ i ∧ i ≤ 30) then r i else s i

/-- The 23 saves determine the 23 reloads. The jump returns to
the buffer lookup with unchanged memory. -/
theorem reload (mapped : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier heap)
    (stack : s 2 = r 2) (live : Intact r m heap) :
    Reaches ⟨btcdRV64GCWriteBarrierBase + 118, s, heap⟩
      ⟨btcdRV64GCWriteBarrierBase + 14, reloaded r s, heap⟩ := by
  suffices path : Arrives ⟨btcdRV64GCWriteBarrierBase + 118, s, heap⟩
      (fun t => t = ⟨btcdRV64GCWriteBarrierBase + 14, reloaded r s, heap⟩) by
    obtain ⟨_, steps, rfl⟩ := path
    exact steps
  rv_block mapped
  simp (disch := decide) only [stack, load live]
  refine ⟨_, .refl, ?_⟩
  congr 1
  funext i
  simp (config := { decide := true }) only [put_apply, ↓reduceIte]
  iterate 23
    refine ite_eq_iff'.mpr ⟨?_, ?_⟩
    · intro eq
      subst i
      rfl
    intro skip
  rw [reloaded, ite_eq_right (by omega)]

end BtcLean.Impl.ISA.RV64.Barrier
