import BtcLean.Impl.ISA.Core.Copy
import BtcLean.Impl.ISA.RV64.WitnessReturn

/-!
  # The RV64 witness program copy loop

  Core copies into the allocation one byte at a time until the
  destination cursor reaches the end of the new vector.

  Checked claims:
  * Each iteration reads and writes one permitted byte.
  * The finite trace copies the exact source and preserves reads
    outside the new buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base src dst : Word} {r : Nat → Word} {n : Nat} {m : Memory} {p : Permissions}

private theorem back (x : Word) : x + (1 + -1) = x := by simp

private def atByte (base src dst : Word) (n : Nat) (r : Nat → Word) (m : Memory)
    (i : Nat) (s : State) : Prop :=
  s.pc = (if n = i then base + 280 else base + 264) ∧ Copy.Prefix m s.mem src dst n i ∧
  s.regs 14 = src + word i ∧ s.regs 15 = dst + word i ∧
  (∀ j, j ≠ 14 → j ≠ 15 → j ≠ 13 → s.regs j = r j)

/-- The linked witness loop copies every program byte into the
new allocation before reaching the output vector update. -/
theorem copyProgram (image : Mapped base coreRV64IsWitnessProgram m)
    (safe : DisjointRead dst n base coreRV64IsWitnessProgram.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (readable : Span p.readable src n) (writable : Span p.writable dst n)
    (source : r 14 = src) (dest : r 15 = dst)
    (limit : r 12 = dst + word n) :
    CheckedArrives p ⟨base + 264, r, m⟩ fun t =>
      t.pc = base + 280 ∧ Copy.Prefix m t.mem src dst n n ∧
      t.regs 14 = src + word n ∧ t.regs 15 = dst + word n ∧
      ∀ j, j ≠ 14 → j ≠ 15 → j ≠ 13 → t.regs j = r j := by
  let inv := atByte base src dst n r m
  have first : inv 0 ⟨base + 264, r, m⟩ := by
    refine ⟨(ite_eq_right (by omega : n ≠ 0)).symm, Copy.start, ?_, ?_, ?_⟩
    · simpa [word] using source
    · simpa [word] using dest
    · intros; rfl
  have next : ∀ i, i < n → ∀ t, inv i t → CheckedArrives p t (inv (i + 1)) := by
    rintro i hi ⟨pc, a, heap⟩ state
    obtain ⟨whereAt, progress, read, write, regs⟩ := state
    dsimp only at whereAt progress read write regs
    rw [ite_eq_right (by omega : n ≠ i)] at whereAt
    subst pc
    have stop : a 12 = dst + word n :=
      (regs _ (by decide) (by decide) (by decide)).trans limit
    have hm := progress.1.mapped safe image
    have after := progress.advance apart bound hi
    have updated := after.1.mapped safe image
    rv_block hm
    rw [read, write, back]
    refine ⟨⟨Nat.mod_one _, readable.field i 1 (by omega)⟩,
      ⟨Nat.mod_one _, writable.field i 1 (by omega)⟩, ?_⟩
    rv_block updated
    rw [stop, Copy.succWord]
    refine ⟨_, .refl, ?_, after, rfl, rfl, ?_⟩
    · dsimp only
      by_cases done : n = i + 1
      · rw [ite_eq_left done]
        rw [ite_eq_right (by simp [done])]
        rfl
      · rw [ite_eq_right done]
        have ne := mt (Copy.ptr_eq dst bound hi).mp done
        rw [ite_eq_left (by simpa using ne)]
        rfl
    · intro j s d v
      simp [put_apply, s, d, v, regs j s d v]
  obtain ⟨t, path, pc, copied, srcEnd, dstEnd, saved⟩ :=
    Copy.run (n := n) (rel := CheckedStep p) inv _ first next
  rw [ite_eq_left rfl] at pc
  exact ⟨t, path, pc, copied, srcEnd, dstEnd, saved⟩

end BtcLean.Impl.ISA.RV64.Verify.Witness
