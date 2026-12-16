import BtcLean.Impl.ISA.RV64.ExecuteProofDer

/-!
  # The RV64 returned digest header

  Checked claims:
  * The final three stores copy the returned digest header into the record.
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

/-- The final header is the returned digest itself. -/
def proofHash (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let mid := storeLE 8 m (sp + 144) (r 11)
  let endCap := storeLE 8 mid (sp + 152) (r 12)
  storeLE 8 endCap (sp + 136) (r 10)

/-- All three returned digest words fit in the local record. -/
theorem proofHash_frame : Framed m (proofHash m sp r) (sp + 56) 104 := by
  unfold proofHash
  iterate 3 apply proofWord (by decide)
  exact fun _ _ _ => rfl

/-- The final three stores copy the returned digest header into the record. -/
theorem proofDigest
    (mapped : Mapped btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify m)
    (ex : TextAccess p btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)
    (safe : DisjointRead sp 160 btcdRV64BaseSigVerifierVerifyBase
      btcdRV64BaseSigVerifierVerify.size)
    (write : Span p.writable sp 160) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64BaseSigVerifierVerifyBase + 190, r, m⟩ (fun t =>
      t.pc = btcdRV64BaseSigVerifierVerifyBase + 196 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.mem = proofHash m sp r) := by
  iterate 3
    rv_block mapped
    simp only [stack, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  refine ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rfl

end BtcLean.Impl.ISA.RV64.Execute
