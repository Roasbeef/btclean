import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteByte

/-!
  # The complete linked signature comparison loop

  Structural induction over the equal-length inputs justifies the two
  byte loads at each iteration and proves finite termination.

  Checked claims:
  * The machine reaches the skip branch exactly on full list equality.
  * Any mismatch reaches the reader with the original memory.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

variable {left right : List UInt8} {last : Word}

/-- The byte loop stops on the first mismatch or after matching the
entire pattern. It reads only inside the supplied equal-length ranges
and leaves all registers outside the two cursors and byte loads intact. -/
theorem compareBytes
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (first : Core.ScriptRange m (q 15) (q 11) left)
    (second : Core.ScriptRange m (q 14) last right)
    (legible : (q 11).toNat ≤ 0x1000000) (endAt : last.toNat ≤ 0x1000000)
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
      have read := first.live.trans_le legible
      have other := second.live.trans_le endAt
      obtain ⟨u, run, pc, mem, same⟩ :=
        deleteByte mapped ex (q := q) (access ⟨Nat.mod_one _, by omega⟩)
          (access ⟨Nat.mod_one _, by omega⟩) first.opcode second.opcode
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
      have rest := ih lhs rhs (endPtr.symm ▸ legible) width done
      rw [← step, ← contents] at rest
      obtain ⟨z, path, finish, final, safe⟩ := rest
      exact ⟨z, through.trans path, by simpa using finish, final.trans contents,
        fun j hj => (safe j hj).trans (held j hj)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
