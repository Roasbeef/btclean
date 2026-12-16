import BtcLean.Impl.ISA.X86.EvalCheckerDispose

/-!
  # Reloading the checked false result after sized delete

  The response may change the volatile registers. The byte saved
  under the vector is authoritative for the following return.

  Checked claims:
  * The link and the saved false byte are readable after the call.
  * The reload produces zero at the common checker epilogue.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs ptr : Word} {len : Nat}

/-- The three writes leave all reads outside a 24-byte interval intact. -/
theorem disposeSaves_frame (m : Memory) (sp count value : Word) :
    Scan.Framed m (disposeSaves m sp count value) (sp - 8) 24 := by
  intro a n gap
  have lo : DisjointRead (sp - 8) 8 a n := by
    simpa using gap.storeField 0 8 (by decide)
  have mid : DisjointRead (sp + 7) 1 a n := by
    change DisjointRead (sp + 7#64) 1 a n
    simpa only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
      using gap.storeField 15 1 (by decide)
  have hi : DisjointRead (sp + 8) 8 a n := by
    change DisjointRead (sp + 8#64) 8 a n
    simpa only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
      using gap.storeField 16 8 (by decide)
  rw [disposeSaves, lo.read_store, mid.read_store, hi.read_store]

/-- The local result byte and the actual CALL link are both present
after the checker requests deletion of a rejected signature. -/
theorem disposeSaves_result (m : Memory) (sp count : Word) :
    let saved := disposeSaves m sp count 0
    readLE saved (sp + 7) 1 = 0 ∧
    readLE saved (sp - 8) 8 = coreAMD64CheckECDSASignatureBase + 519 := by
  dsimp only [disposeSaves]
  refine ⟨?_, Scan.read_eight ..⟩
  have away : DisjointRead (sp - 8) 8 (sp + 7) 1 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.reduceNeg]
    exact DisjointRead.atOffsets sp (by decide)
  rw [away.read_store, Btcd.RiscV.readByte]
  simp [storeLE]

/-- The verifier's saved zero byte determines RAX at the common
epilogue independently of the deallocator's result registers. -/
theorem disposed (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (bp : r 5 = sp + 208) (read : UserSpan p.readable (sp + 7) 1)
    (failed : readLE m (sp + 7#64) 1 = 0) :
    CheckedArrives p ⟨base + 519, r, f, m, fs⟩ (fun t =>
      t.pc = base + 461 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 5 = r 5) := by
  x86_block code
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, failed]
  exact ⟨read, (ex.2 461 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, bp⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
