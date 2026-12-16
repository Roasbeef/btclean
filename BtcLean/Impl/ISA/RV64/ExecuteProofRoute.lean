import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.RV64.ExecuteProofSubmit

/-!
  # The nil-cache checkSignature path

  Checked claims:
  * The actual zero cache bypasses the cached case and forwards the active record.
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

/-- The guard, repeated save and cache test reach verifySigCheck with
the selected record pointer and the actual continuation at +54. -/
theorem proofRoute
    (mapped : Mapped btcdRV64CheckSignatureBase btcdRV64CheckSignature m)
    (ex : TextAccess p btcdRV64CheckSignatureBase btcdRV64CheckSignature.size)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (top : r 2 = sp + 24) (write : DataAccess p.writable (sp + 0#64) 8)
    (safe : DisjointRead (sp + 0#64) 8
      btcdRV64CheckSignatureBase btcdRV64CheckSignature.size)
    (cache : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64CheckSignatureBase, r, m⟩ (fun t =>
      t.pc = btcdRV64VerifySigCheckBase ∧ t.regs 1 = btcdRV64CheckSignatureBase + 54 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 11 ∧
      t.mem = storeLE 8 m (sp + 0#64) (r 1)) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨write, ?_⟩
  have saved := mapped.afterStore 8 (r 1) safe
  rv_block saved
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨write, ?_⟩
  rw [store64_twice]
  rv_block saved
  rw [cache, ite_eq_left (by decide)]
  rv_block saved
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
