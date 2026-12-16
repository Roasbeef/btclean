import BtcLean.Impl.ISA.RV64.ExecuteProofBlank

/-!
  # The RV64 public key header

  Checked claims:
  * The first copy reloads the saved base verifier and its public key.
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

/-- The local record stores the length and capacity before the pointer. -/
def proofCopy (m : Memory) (sp off : Word) (src : Word) : Memory :=
  let mid := storeLE 8 m (sp + (off + 8)) (readLE m (src + 8) 8)
  let endCap := storeLE 8 mid (sp + (off + 16)) (readLE m (src + 16) 8)
  storeLE 8 endCap (sp + off) (readLE m src 8)

/-- A complete copied slice fits in the local record. -/
theorem proofCopy_frame {off src : Word} (lo : 56 ≤ off.toNat) (hi : off.toNat ≤ 136) :
    Framed m (proofCopy m sp off src) (sp + 56) 104 := by
  unfold proofCopy
  iterate 3 apply proofWord (by simp [BitVec.toNat_sub, BitVec.toNat_add]; omega)
  exact fun _ _ _ => rfl

/-- The first copy reloads the saved base verifier and its public key. -/
theorem proofKey
    (mapped : Mapped btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify m)
    (ex : TextAccess p btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)
    (safe : DisjointRead sp 160 btcdRV64BaseSigVerifierVerifyBase
      btcdRV64BaseSigVerifierVerify.size)
    (write : Span p.writable sp 160) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp)
    (slot : DataAccess p.readable (sp + 168) 8)
    (saved : readLE m (sp + 168) 8 = ptr)
    (words : Span p.readable ptr 112) (align : ptr.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64BaseSigVerifierVerifyBase + 134, r, m⟩ (fun t =>
      t.pc = btcdRV64BaseSigVerifierVerifyBase + 154 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = r 5 ∧ t.regs 6 = ptr ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.mem = proofCopy m sp 64 (ptr + 56)) := by
  rv_block mapped
  simp only [stack, saved, store64]
  refine ⟨slot, ?_⟩
  iterate 3 refine ⟨Spend.rvSlot words align (by decide) (by decide) (by decide), ?_⟩
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro mapped
  iterate 2
    rv_block mapped
    simp only [stack, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  refine ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [proofCopy, BitVec.add_assoc, BitVec.reduceAdd]; rfl

end BtcLean.Impl.ISA.RV64.Execute
