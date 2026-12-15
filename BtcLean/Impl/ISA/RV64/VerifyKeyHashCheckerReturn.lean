import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerStart

/-!
  # Returning false for a public key of the wrong shape

  A failed length or tag test clears the return register. The checked
  exit reloads the canary before restoring all eight saved registers.

  Checked claims:
  * At the common rejection block, the checker returns zero through
    the saved link and leaves the original memory intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

/-- A key rejected before the copy returns false through the caller's
own link after the guard check and complete register restoration. -/
theorem returnBadKey
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (live : CheckerLive r q) (saved : CheckerSaved r m)
    (top : r 2 = checkFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64CheckECDSASignatureBase + 106, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64CheckECDSASignatureBase
        coreRV64CheckECDSASignature.size) := Need.some.mpr ex
  obtain ⟨stack, cell, gp, tp, s8, s9, s10, s11⟩ := live
  obtain ⟨canary, link, s0, s1, s2, s3, s4, s5, s6, s7⟩ := saved
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, cell, canary, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  iterate 9 refine ⟨access (by decide), ?_⟩
  rw [link, even, s0, s1, s2, s3, s4, s5, s6, s7]
  exact ⟨rfl, ⟨rfl, top.symm, gp, tp, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, s8, s9, s10, s11⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
