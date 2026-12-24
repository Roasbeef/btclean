import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteCompare
import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteAppend

/-!
  # Comparing the signature pattern at any address

  The byte loop reads one byte of the pattern and one byte of the script
  code. Each of them can be in a stack object or on the heap.

  Checked claims:
  * The loop reaches the match branch exactly when both ranges are equal.
  * Only the two cursors and the two loaded bytes change.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open KeyHash (deleteByte advanceByte)

set_option maxRecDepth 65536

variable {q : Nat → Word} {m : Memory} {left right : List UInt8} {last : Word}

/-- Every byte of a half-open address range is readable. -/
def Legible (p stop : Word) : Prop :=
  ∀ x : Word, p.toNat ≤ x.toNat → x.toNat < stop.toNat → permissions.readable x

/-- A readable address admits a one-byte load. -/
theorem byteAccess {p : Word} (h : permissions.readable p) :
    DataAccess permissions.readable p 1 := by
  refine ⟨Nat.mod_one _, by have := p.isLt; omega, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  simpa using h

/-- The byte loop stops on the first mismatch or after matching the
entire pattern. It reads only inside the supplied equal-length ranges
and leaves all registers outside the two cursors and byte loads intact. -/
theorem compareBytes
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (first : Core.ScriptRange m (q 15) (q 11) left)
    (second : Core.ScriptRange m (q 14) last right)
    (legible : Legible (q 15) (q 11)) (visible : Legible (q 14) last)
    (width : left.length = right.length) (live : left ≠ []) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 270, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + (if left = right then 370 else 282) ∧ t.mem = m ∧
      ∀ j, j ∉ [12, 13, 14, 15] → t.regs j = q j) := by
  induction left generalizing right q with
  | nil => exact (live rfl).elim
  | cons a xs ih =>
    cases right with
    | nil => simp at width
    | cons c ys =>
      obtain ⟨u, run, pc, mem, same⟩ :=
        deleteByte mapped ex (q := q) (byteAccess (legible _ (Nat.le_refl _) first.live))
          (byteAccess (visible _ (Nat.le_refl _) second.live)) first.opcode second.opcode
      by_cases eq : a = c
      case neg =>
        rw [ite_eq_right eq] at pc
        refine ⟨u, run, by simpa [eq] using pc, mem, ?_⟩
        intro j hj
        apply same
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
        tauto
      subst c
      rw [ite_eq_left rfl] at pc
      have rule := advanceByte (q := u.regs) mapped ex
      rw [← pc, ← mem] at rule
      obtain ⟨v, advance, step, heap, l, r, keep⟩ := rule
      have held : ∀ j, j ∉ [12, 13, 14, 15] → v.regs j = q j := by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        exact (keep j (by simp; tauto)).trans (same j (by simp; tauto))
      have endPtr := held 11 (by decide)
      have lhs : Core.ScriptRange m (v.regs 15) (v.regs 11) xs := by
        rw [l, same 15 (by decide), endPtr]
        exact first.drop (k := 1) (by simp)
      have rhs : Core.ScriptRange m (v.regs 14) last ys := by
        rw [r, same 14 (by decide)]
        exact second.drop (k := 1) (by simp)
      rw [← l, ← keep 11 (by decide)] at step
      simp only [lhs.empty] at step
      have through : CheckedTrace permissions
          ⟨coreRV64FindAndDeleteBase + 270, q, m⟩ v := run.trans advance
      have contents := heap.trans mem
      simp only [List.length_cons, Nat.add_right_cancel_iff] at width
      by_cases done : xs = []
      · have empty : ys = [] := List.length_eq_zero_iff.mp (by rw [← width, done]; rfl)
        rw [ite_eq_left done] at step
        exact ⟨v, through, by simpa [done, empty] using step, contents, held⟩
      rw [ite_eq_right done] at step
      have legible₁ : Legible (v.regs 15) (v.regs 11) := by
        have one := first.span
        have two := lhs.span
        rw [endPtr] at two ⊢
        simp only [List.length_cons] at one
        exact fun x low high => legible x (by omega) high
      have visible₁ : Legible (v.regs 14) last := by
        have one := second.span
        have two := rhs.span
        simp only [List.length_cons] at one
        exact fun x low high => visible x (by omega) high
      have rest := ih lhs rhs legible₁ visible₁ width done
      rw [← step, ← contents] at rest
      obtain ⟨z, path, finish, final, safe⟩ := rest
      exact ⟨z, through.trans path, by simpa using finish, final.trans contents,
        fun j hj => (safe j hj).trans (held j hj)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
