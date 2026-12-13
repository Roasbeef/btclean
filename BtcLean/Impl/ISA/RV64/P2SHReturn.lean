import BtcLean.Impl.ISA.RV64.P2SHEntry

/-!
  # Core P2SH guard check and return

  The false exits join the final comparison just before the guard
  check. The predicate restores the saved link and its caller frame.

  Checked claims:
  * Every computed Boolean survives the checked epilogue.
  * An early mismatch returns false.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.P2SH

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {base sp guard : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {ok : Bool}

/-- The linked helper preserves the saved registers and changes only
its private frame while returning the computed Boolean. -/
def Result (r : Nat → Word) (m : Memory) (sp : Word) (ok : Bool) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = (if ok then 1 else 0) ∧
    Framed m t.mem sp 32

/-- The checked return transfers the predicate result through a0 and
restores the caller after comparing the saved and current guards. -/
theorem finish {pc : Word} (mapped : Text.Mapped base coreRV64IsPayToScriptHash heap)
    (ex : TextAccess p base coreRV64IsPayToScriptHash.size)
    (read : Span p.readable sp 32) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 32) (link : r 1 &&& ~~~1 = r 1)
    (valid : DataAccess p.readable guard 8) (apart : DisjointRead sp 32 guard 8)
    (live : Live r regs sp guard) (saved : Saved r m heap sp guard)
    (value : (pc = base + 32 ∧ ok = false) ∨
      (pc = base + 34 ∧ regs 10 = if ok then 1 else 0)) :
    Returns p ⟨pc, regs, heap⟩ (Result r m sp ok) := by
  obtain ⟨top, ptr, keep⟩ := live
  obtain ⟨frame, copy, ret⟩ := saved
  change RunToRetC (some p) _ _
  have exec : Need (some p) (fun p => TextAccess p base coreRV64IsPayToScriptHash.size) :=
    Need.some.mpr ex
  rcases value with ⟨rfl, rfl⟩ | ⟨rfl, value⟩
  all_goals
    rv_block mapped
    rw [top, ptr]
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), valid, ?_⟩
    erw [copy, frame _ _ apart, BitVec.xor_self, ite_eq_right (by decide)]
    rv_block mapped
    rw [top]
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    erw [ret]
    simp (config := { decide := true }) (disch := decide) only [Result, GetOp.Restored,
      put_apply, ↓reduceIte, link, stack, keep, true_and]
    first | exact frame | exact ⟨value, frame⟩

end BtcLean.Impl.ISA.RV64.Verify.P2SH
