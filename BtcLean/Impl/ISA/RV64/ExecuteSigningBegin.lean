import BtcLean.Impl.ISA.RV64.ExecuteSigningLocal
import BtcLean.Impl.ISA.RV64.ExecuteCloneWords

/-!
  # Moving the transaction into the signing workspace

  Checked claims:
  * The two adjacent regions of the signing frame are disjoint.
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

/-- The routine copies eight words from the returned header into its working copy. -/
theorem signingBegin
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (top : r 2 = sp)
    (safe : DisjointRead (sp + 72) 64 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (read : Span p.readable (sp + 144) 64) (write : Span p.writable (sp + 72) 64)
    (a : (sp + 144).toNat % 8 = 0) (b : (sp + 72).toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 152, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 224 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = copyVerifier m (sp + 144) (sp + 72) 8) := by
  have img : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash
      (copyVerifier m (sp + 144) (sp + 72) 0) := mapped
  rv_block img
  simp only [top, store64]
  apply cloneWord img safe read write a b (by simp [word]) (by simp [word]) (by decide)
  intro img
  iterate 7
    rv_block img
    simp only [store64]
    apply cloneWord img safe read write a b
      (by simp [BitVec.add_assoc, word]) (by simp [BitVec.add_assoc, word]) (by decide)
    intro img
  exact ⟨_, .refl, rfl, top, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
