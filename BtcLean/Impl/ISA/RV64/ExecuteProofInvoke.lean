import BtcLean.Impl.ISA.RV64.ExecuteProofRoute

/-!
  # The RV64 ECDSA verification call

  Checked claims:
  * The zero tag selects the branch that consumes key, DER and digest.
  * The actual return link follows the JAL to ECDSAVerify.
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

/-- The actual verification record supplies all three slices through
the argument loads on the ECDSA branch. -/
theorem proofInvoke
    (mapped : Mapped btcdRV64VerifySigCheckBase btcdRV64VerifySigCheck m)
    (ex : TextAccess p btcdRV64VerifySigCheckBase btcdRV64VerifySigCheck.size)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (top : r 2 = sp + 80) (write : DataAccess p.writable (sp + 0#64) 8)
    (safe : DisjointRead (sp + 0#64) 8
      btcdRV64VerifySigCheckBase btcdRV64VerifySigCheck.size)
    (read : Span p.readable (r 10) 104) (align : (r 10).toNat % 8 = 0)
    (apart : DisjointRead (sp + 0#64) 8 (r 10) 104)
    (tag : readLE m (r 10) 1 = 0) :
    CheckedArrives p ⟨btcdRV64VerifySigCheckBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ECDSAVerifyBase ∧ t.regs 1 = btcdRV64VerifySigCheckBase + 106 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = storeLE 8 m (sp + 0#64) (r 1) ∧
      t.regs 10 = readLE m (r 10 + 8) 8 ∧
      t.regs 11 = readLE m (r 10 + 16) 8 ∧
      t.regs 12 = readLE m (r 10 + 24) 8 ∧
      t.regs 13 = readLE m (r 10 + 32) 8 ∧
      t.regs 14 = readLE m (r 10 + 40) 8 ∧
      t.regs 15 = readLE m (r 10 + 48) 8 ∧
      t.regs 16 = readLE m (r 10 + 80) 8 ∧
      t.regs 17 = readLE m (r 10 + 88) 8 ∧
      t.regs 8 = readLE m (r 10 + 96) 8) := by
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
  have byte := apart.field 0 1 (by decide)
  rw [show r 10 + BitVec.ofNat 64 0 = r 10 from BitVec.add_zero _] at byte
  rw [byte.read_store, tag]
  refine ⟨?_, ?_⟩
  · simpa using Spend.rvSlot (off := 0) (n := 1) read align (by decide) (by decide)
      (by decide)
  rw [ite_eq_left (by decide)]
  rv_block saved
  iterate 9 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  refine ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, ?_⟩
  have get (off : Word) (fit : off.toNat + 8 ≤ 104) :
      DisjointRead (sp + 0#64) 8 (r 10 + off) 8 := by
    simpa using apart.field off.toNat 8 fit
  iterate 8 refine ⟨(get _ (by decide)).read_store _ _, ?_⟩
  exact (get _ (by decide)).read_store _ _

end BtcLean.Impl.ISA.RV64.Execute
