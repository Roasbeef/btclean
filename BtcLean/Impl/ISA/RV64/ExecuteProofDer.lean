import BtcLean.Impl.ISA.RV64.ExecuteProofKey

/-!
  # The RV64 two signature headers

  Checked claims:
  * Both copies load the same truncated signature from the base verifier.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

variable {ptr : Word}

/-- Both copies load the same truncated signature from the base verifier. -/
theorem proofDer
    (mapped : Mapped btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify m)
    (ex : TextAccess p btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)
    (safe : DisjointRead sp 160 btcdRV64BaseSigVerifierVerifyBase
      btcdRV64BaseSigVerifierVerify.size)
    (write : Span p.writable sp 160) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp)
    (second : Bool) (base : r 6 = ptr)
    (words : Span p.readable ptr 112) (align : ptr.toNat % 8 = 0) :
    CheckedArrives p
      ⟨btcdRV64BaseSigVerifierVerifyBase + (if second then 172 else 154), r, m⟩ (fun t =>
      t.pc = btcdRV64BaseSigVerifierVerifyBase + (if second then 190 else 172) ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = r 5 ∧ t.regs 6 = ptr ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.mem = proofCopy m sp (if second then 112 else 88) (ptr + 32)) := by
  cases second <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rv_block mapped
    simp only [stack, base, store64]
    iterate 3 refine ⟨Spend.rvSlot words align (by decide) (by decide) (by decide), ?_⟩
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
    iterate 2
      rv_block mapped
      simp only [stack, store64]
      apply frameStore mapped safe write aligned (by decide) (by decide)
      intro mapped
    refine ⟨_, .refl, rfl, stack, rfl, rfl, base, rfl, rfl, rfl, ?_⟩
    simp only [proofCopy, BitVec.add_assoc, BitVec.reduceAdd]; rfl

end BtcLean.Impl.ISA.RV64.Execute
