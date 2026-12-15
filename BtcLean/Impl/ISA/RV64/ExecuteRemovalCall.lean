import BtcLean.Impl.ISA.RV64.ExecuteLegacyCall
import BtcLean.Impl.ISA.LegacyImages

/-!
  # The linked RV64 call to removeSignature

  The base verifier passes its fourth slice first and its original
  signature second. It saves the receiver for the later digest call.

  Checked claims:
  * A sufficient stack guard and the two actual header reads reach
    removeSignature with both complete slices and link +54.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- The method stores its return and the original embedded receiver. -/
def removalSetup (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 0) (r 1)) (sp + 168) (r 10)

/-- The two stores leave every disjoint read unchanged. -/
theorem removalSetup_frame : Framed m (removalSetup m sp r) sp 176 := by
  unfold removalSetup
  iterate 2 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The linked base verifier enters removeSignature with the script
and signature slices selected by the actual embedded verifier. -/
theorem callRemoval
    (mapped : Mapped btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify m)
    (ex : TextAccess p btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2 + -32).toNat)
    (stack : r 2 = sp + 160) (write : Span p.writable sp 176)
    (aligned : sp.toNat % 8 = 0)
    (safe : DisjointRead sp 176
      btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)
    (read : Span p.readable (r 10) 104) (align : (r 10).toNat % 8 = 0)
    (apart : DisjointRead sp 176 (r 10) 104) :
    CheckedArrives p ⟨btcdRV64BaseSigVerifierVerifyBase, r, m⟩ (fun t =>
      t.pc = btcdRV64RemoveSignatureBase ∧
      t.regs 1 = btcdRV64BaseSigVerifierVerifyBase + 54 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.mem = removalSetup m sp r ∧
      SliceAt m (r 10 + 80) (t.regs 10) (t.regs 11) (t.regs 12) ∧
      SliceAt m (r 10 + 8) (t.regs 13) (t.regs 14) (t.regs 15)) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd, store64]
  apply frameStore saved safe write aligned (by decide) (by decide)
  intro ready
  rv_block ready
  iterate 6 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  refine ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, ?_, ?_⟩ <;>
    simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] <;>
    constructor <;> try constructor
  all_goals exact (removalSetup_frame _ _ (apart.field _ _ (by decide))).symm

end BtcLean.Impl.ISA.RV64.Execute
