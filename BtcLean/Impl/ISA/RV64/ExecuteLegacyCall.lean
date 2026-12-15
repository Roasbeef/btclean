import BtcLean.Impl.ISA.RV64.ExecuteVerifierRoute

/-!
  # The RV64 btcd legacy verification arm

  The tag byte selects the embedded verifier. Both link saves
  use the same word of the 24-byte frame.

  Checked claims:
  * A tag of one reaches the actual base verifier at link +68.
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

/-- The checked guard and frame setup preserve the caller link.
The actual tag selects the linked base method with the embedded
receiver eight bytes past the outer verifier. -/
theorem callLegacyMethod
    (mapped : Mapped btcdRV64SigVerifierVerifyBase btcdRV64SigVerifierVerify m)
    (ex : TextAccess p btcdRV64SigVerifierVerifyBase btcdRV64SigVerifierVerify.size)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (top : r 2 = sp + 24) (write : DataAccess p.writable (sp + 0#64) 8)
    (safe : DisjointRead (sp + 0#64) 8
      btcdRV64SigVerifierVerifyBase btcdRV64SigVerifierVerify.size)
    (read : DataAccess p.readable (r 10) 1)
    (apart : DisjointRead (sp + 0#64) 8 (r 10) 1)
    (tag : readLE m (r 10) 1 = 1) :
    CheckedArrives p ⟨btcdRV64SigVerifierVerifyBase, r, m⟩ (fun t =>
      t.pc = btcdRV64BaseSigVerifierVerifyBase ∧
      t.regs 1 = btcdRV64SigVerifierVerifyBase + 68 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = r 10 + 8 ∧ t.mem = storeLE 8 m (sp + 0#64) (r 1)) := by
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
  rw [apart.read_store, tag]
  refine ⟨read, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block saved
  rv_block saved
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
