import BtcLean.Impl.ISA.RV64.WitnessEntry

/-!
  # Core RV64 witness program mismatch

  A mismatch arrives at the false assignment or at the guard check
  with the return value already zero.

  Checked claims:
  * Both exits check the guard and restore the saved registers.
  * The common restore preserves a0. The mismatch returns zero.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- The shared guard and register restoration preserve a0 and all
memory as they were at entry to the epilogue. -/
theorem restore (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (read : Span p.readable sp 96) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 96) (link : r 1 &&& ~~~1 = r 1)
    (valid : DataAccess p.readable guard 8) (saved : Spills r m sp (readLE m guard 8))
    (held : Live r regs sp guard) :
    Returns p ⟨base + 104, regs, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = regs 10 ∧ t.mem = m) := by
  have exec : Need (some p) (fun p => TextAccess p base coreRV64IsWitnessProgram.size) :=
    Need.some.mpr ex
  obtain ⟨top, ptr, gp, tp, u, v, w, x, y, z⟩ := held
  obtain ⟨copy, ret, s0, s1, s2, s3, s4, s5⟩ := saved
  change RunToRetC (some p) _ _
  rv_block mapped
  rw [top, ptr]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), valid, ?_⟩
  erw [copy, BitVec.xor_self, ite_eq_right (by decide)]
  rv_block mapped
  rw [top]
  iterate 7 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  simp only [BitVec.reduceAdd, ret, s0, s1, s2, s3, s4, s5]
  simp (config := { decide := true }) only [GetOp.Restored, put_apply,
    ↓reduceIte, link, stack, gp, tp, u, v, w, x, y, z, true_and]


/-- The two false exits preserve the live registers and current memory. -/
def Miss (base sp guard : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.mem = m ∧ Live r t.regs sp guard ∧
    (t.pc = base + 102 ∨ (t.pc = base + 104 ∧ t.regs 10 = 0))

/-- Either mismatch branch returns false to the original caller. -/
theorem finish {t : State} (mapped : Text.Mapped base coreRV64IsWitnessProgram heap)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (read : Span p.readable sp 96) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 96) (link : r 1 &&& ~~~1 = r 1)
    (valid : DataAccess p.readable guard 8) (apart : DisjointRead sp 96 guard 8)
    (saved : Saved r m heap sp guard) (miss : Miss base sp guard r heap t) :
    Returns p t (ShortReturn r m sp 96) := by
  obtain ⟨pc, regs, mem⟩ := t
  obtain ⟨same, live, branch⟩ := miss
  dsimp only at same live branch
  subst mem
  have exec : Need (some p) (fun p => TextAccess p base coreRV64IsWitnessProgram.size) :=
    Need.some.mpr ex
  have back (rs : Nat → Word) (held : Live r rs sp guard) (zero : rs 10 = 0) :
      Returns p ⟨base + 104, rs, heap⟩ (ShortReturn r m sp 96) := by
    have spills : Spills r heap sp (readLE heap guard 8) := by
      rw [saved.1 _ _ apart]
      exact saved.2
    obtain ⟨before, out, path, ret, step, pc, restored, value, same⟩ :=
      restore mapped ex read aligned stack link valid spills held
    exact ⟨before, out, path, ret, step, pc, restored, value.trans zero, same.symm ▸ saved.1⟩
  rcases branch with rfl | ⟨rfl, value⟩
  · change RunToRetC (some p) _ _
    rv_block mapped 104
    refine back _ ?_ rfl
    simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte]
    exact live
  exact back regs live value

end BtcLean.Impl.ISA.RV64.Verify.Witness
