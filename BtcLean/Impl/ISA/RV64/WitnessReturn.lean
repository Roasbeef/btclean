import BtcLean.Impl.ISA.RV64.WitnessEntry

/-!
  # Core RV64 witness program mismatch

  A mismatch arrives at the false assignment or at the guard check
  with the return value already zero.

  Checked claims:
  * Both exits check the guard and restore the saved registers.
  * The original caller receives zero in a0.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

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
    obtain ⟨top, ptr, gp, tp, u, v, w, x, y, z⟩ := held
    obtain ⟨frame, copy, ret, s0, s1, s2, s3, s4, s5⟩ := saved
    change RunToRetC (some p) _ _
    rv_block mapped
    rw [top, ptr]
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), valid, ?_⟩
    erw [copy, frame _ _ apart, BitVec.xor_self, ite_eq_right (by decide)]
    rv_block mapped
    rw [top]
    iterate 7 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    simp only [BitVec.reduceAdd, ret, s0, s1, s2, s3, s4, s5]
    simp (config := { decide := true }) only [GetOp.Restored, ShortReturn, put_apply,
      ↓reduceIte, link, stack, gp, tp, u, v, w, x, y, z, true_and]
    exact ⟨zero, frame⟩
  rcases branch with rfl | ⟨rfl, value⟩
  · change RunToRetC (some p) _ _
    rv_block mapped 104
    refine back _ ?_ rfl
    simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte]
    exact live
  exact back regs live value

end BtcLean.Impl.ISA.RV64.Verify.Witness
