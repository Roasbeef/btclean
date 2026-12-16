import BtcLean.Impl.ISA.X86.EvalCheckerDisposed

/-!
  # Reloading the saved verifier result after sized delete

  The response may change the volatile registers. The byte saved
  under the vector is authoritative for the following return.

  Checked claims:
  * The link and the saved low byte are readable after the call.
  * The reload produces the exact Boolean at the common checker epilogue.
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

variable {ok : Bool}

/-- Only AL matters when saving the checker result. Higher bits of
the verifier's return register can remain arbitrary. -/
theorem disposeSaves_status (m : Memory) (sp count value : Word)
    (byte : value.truncate 8 = (if ok then 1 else 0)) :
    let saved := disposeSaves m sp count value
    readLE saved (sp + 7) 1 = (if ok then 1 else 0) ∧
    readLE saved (sp - 8) 8 = coreAMD64CheckECDSASignatureBase + 519 := by
  dsimp only [disposeSaves]
  refine ⟨?_, Scan.read_eight ..⟩
  have away : DisjointRead (sp - 8) 8 (sp + 7) 1 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.reduceNeg]
    exact DisjointRead.atOffsets sp (by decide)
  rw [away.read_store, Btcd.RiscV.readByte]
  simp only [storeLE, BitVec.sub_self]
  simp [byte]
  cases ok <;> rfl

/-- Reloading the saved Boolean after sized delete gives exactly zero
or one at the checker epilogue, independently of service clobbers. -/
theorem disposedStatus (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (bp : r 5 = sp + 208) (read : UserSpan p.readable (sp + 7) 1)
    (saved : readLE m (sp + 7#64) 1 = (if ok then 1 else 0)) :
    CheckedArrives p ⟨base + 519, r, f, m, fs⟩ (fun t =>
      t.pc = base + 461 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 0 = (if ok then 1 else 0) ∧ t.regs 5 = r 5) := by
  cases ok
  · exact disposed code ex bp read saved
  x86_block code
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, saved]
  exact ⟨read, (ex.2 461 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, bp⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
