import BtcLean.Impl.ISA.X86.EvalDeletionCompare

/-!
  # The complete FindAndDelete byte comparison

  The comparison stops at the first unequal byte or at the actual
  exclusive end of the signature encoding. Both inputs and permissions
  advance together.

  Checked claims:
  * Equal nonempty ranges reach the count update.
  * A differing byte reaches the reader with unchanged memory.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {a c : UInt8} {q : Nat → Word} {last : Word} {left right : List UInt8}

/-- Scanning two equal-length nonempty ranges branches to the count
update exactly on byte equality. The loop changes only RAX, RCX and
R11 among the integer registers. -/
theorem compareBytes (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (pattern : ScriptRange m (r 0) (r 2) left)
    (scriptBytes : ScriptRange m (r 11) last right)
    (read : UserSpan p.readable (r 0) left.length)
    (other : UserSpan p.readable (r 11) right.length)
    (pos : left ≠ []) (width : left.length = right.length) :
    ∃ t, CheckedTrace p ⟨base + 369, r, f, m, fs⟩ t ∧
      t.pc = base + (if left = right then 528 else 377) ∧ t.mem = m ∧ t.fsBase = fs ∧
      ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 11 → t.regs i = r i := by
  induction left generalizing right r f with
  | nil => contradiction
  | cons a xs ih =>
    cases right with
    | nil => simp at width
    | cons c ys =>
      simp only [List.length_cons, Nat.succ.injEq] at width
      obtain ⟨_, u, path, site, mem, tls, regs⟩ := compareByte (f := f) (fs := fs)
        code ex pattern.opcode scriptBytes.opcode
        (by simpa using read.field 0 1 (by simp))
        (by simpa using other.field 0 1 (by simp))
      by_cases same : a = c
      · subst c
        rw [ite_eq_left rfl] at site
        obtain ⟨_, v, step, pc, saved, baseFS, l, h, kept⟩ :=
          stepByte (r := u.regs) (fs := fs) (f := u.flags) code ex
        rw [← site, ← mem, ← tls] at step
        have hold : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 11 → v.regs i = r i := by
          intro i lo one hi
          exact (kept i lo hi).trans (regs i one)
        rw [regs 0 (by decide)] at l
        rw [regs 11 (by decide)] at h
        rw [regs 0 (by decide), regs 2 (by decide)] at pc
        have rest : ScriptRange m (r 0 + 1) (r 2) xs :=
          pattern.drop (k := 1) (by simp)
        simp only [rest.empty] at pc
        simp only [List.cons.injEq, true_and]
        by_cases done : xs = []
        · subst xs
          have : ys = [] := List.length_eq_zero_iff.mp width.symm
          subst ys
          exact ⟨v, path.trans step, pc, saved, baseFS, hold⟩
        rw [ite_eq_right done] at pc
        obtain ⟨t, run, endPC, finalMem, finalFS, sameRegs⟩ := ih (f := v.flags)
          (r := v.regs) (right := ys)
          (by rw [l, hold 2 (by decide) (by decide) (by decide)]; exact rest)
          (by rw [h]; exact scriptBytes.drop (k := 1) (by simp))
          (by rw [l]; exact read.field 1 _ (by simp [Nat.add_comm]))
          (by rw [h]; exact other.field 1 _ (by simp [Nat.add_comm])) done width
        rw [← pc, ← saved, ← baseFS] at run
        exact ⟨t, (path.trans step).trans run, endPC, finalMem, finalFS,
          fun i lo one hi => (sameRegs i lo one hi).trans (hold i lo one hi)⟩
      · rw [ite_eq_right same] at site
        simp only [List.cons.injEq, same, false_and, ite_false]
        exact ⟨u, path, site, mem, tls, fun i _ one _ => regs i one⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
