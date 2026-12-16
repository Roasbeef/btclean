import BtcLean.Impl.ISA.X86.VerifyUnlockSigStore

/-!
  # Saved words and disjoint writes in the inline insert

  The helper's link to memmove lies below its local frame. The five
  incoming register values sit above the canary and below the link
  to the signature builder.

  Checked claims:
  * Only the 64-byte helper region and inline script need exclusion.
  * All five saved words, the checked canary and the link are intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

/-- The two stores in the script preserve every disjoint read. -/
theorem placedFrame (m : Memory) (ref : Word) :
    Scan.Framed m (placed m (helperSP + 80) ref 0) (helperSP + 80) 32 := by
  unfold placed
  iterate 2 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The insertion preserves all reads outside its new stack frame
and the 32-byte destination script. -/
theorem inserted_kept (st : AtShift insertSP 0 z stub)
    (a : Word) (n : Nat) (stack : DisjointRead (insertSP - 8) 64 a n)
    (script : DisjointRead (helperSP + 80) 32 a n) :
    readLE (inserted z) a n = readLE z.mem a n := by
  rw [inserted, ← st.mem, placedFrame _ _ _ _ script, AtShift.frame st _ _ stack]

/-- The guard and the requested five saves still contain their
entry values immediately before the epilogue. -/
theorem inserted_saved (z : State) :
    readLE (inserted z) (insertSP + 8) 8 = readLE z.mem (z.fsBase + 40) 8 ∧
      readLE (inserted z) (insertSP + 16) 8 = z.regs 3 ∧
      readLE (inserted z) (insertSP + 24) 8 = z.regs 5 ∧
      readLE (inserted z) (insertSP + 32) 8 = z.regs 12 ∧
      readLE (inserted z) (insertSP + 40) 8 = z.regs 13 ∧
      readLE (inserted z) (insertSP + 48) 8 = z.regs 14 := by
  simp (disch := first | apply separate <;> decide | fail) only
    [inserted, placed, shifted, Eval.InlineInsert.prologue, DisjointRead.read_store,
      Scan.read_eight, true_and]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The canary agrees with the reloaded thread guard. The original
nested link is unchanged and is canonical for all three prefixes. -/
theorem SignatureInsert.links
    (h : SignatureInsert hash signature key array ptr address v u entry s t z)
    (st : AtShift insertSP 0 z stub) :
    readLE (inserted z) (insertSP + 8) 8 = readLE (inserted z) (z.fsBase + 40) 8 ∧
      readLE (inserted z) (insertSP + 56) 8 =
        coreAMD64BuildSignatureScriptBase + continuation signature.length ∧
      (readLE (inserted z) (insertSP + 56) 8).toNat < 2 ^ 47 := by
  have link : readLE (inserted z) (insertSP + 56) 8 =
      coreAMD64BuildSignatureScriptBase + continuation signature.length := by
    rw [inserted_kept st _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))]
    exact (show insertSP + 56 = z.regs 4 from h.called.top.symm).symm ▸ h.called.link
  refine ⟨?_, link, ?_⟩
  · rw [(inserted_saved z).1, h.called.tls, h.start.path.tls,
      inserted_kept st _ _ (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
  rw [link, continuation]
  split_ifs <;> decide

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
