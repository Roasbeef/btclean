import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubEnter

/-!
  # Releasing the signature copy after RV64 verification

  The verifier's Boolean moves to a saved register before sized
  delete. The release uses the allocated capacity, including the
  last byte removed for hashing, even if the body was empty.

  Checked claims:
  * The checker sends the original pointer and full size to delete.
  * The checked return restores the link and passes on the saved result.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (signatureBuffer headers reader)
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Verify (child)

variable {a b c out x y z : State} {n : Nat}

/-- The checker saves the actual result and passes the pointer and
capacity of the shortened vector to the linked sized delete. -/
theorem checkerDispose
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (live : CheckerLive r q)
    (first : readLE m (deleteFrame + 8) 8 = signatureBuffer)
    (limit : readLE m (deleteFrame + 24) 8 = signatureBuffer + word n) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 342, q, m⟩ (fun t =>
      t.pc = coreRV64SizedDeleteBase ∧ t.regs 1 = coreRV64CheckECDSASignatureBase + 366 ∧
      t.regs 10 = signatureBuffer ∧ t.regs 11 = word n ∧ t.regs 8 = q 10 ∧
      CheckerLive r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [live.1, first, limit]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, rfl, live, rfl⟩
  change signatureBuffer + word n - signatureBuffer = word n
  simp

/-- On return from sized delete the checker reloads all spills,
checks the guard and returns the previously saved result. -/
theorem checkerDisposed
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (live : CheckerLive r q) (saved : CheckerSaved r m)
    (top : r 2 = checkFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64CheckECDSASignatureBase + 366, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = q 8 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64CheckECDSASignatureBase
        coreRV64CheckECDSASignature.size) := Need.some.mpr ex
  obtain ⟨stack, cell, gp, tp, s8, s9, s10, s11⟩ := live
  obtain ⟨canary, link, s0, s1, s2, s3, s4, s5, s6, s7⟩ := saved
  change RunToRetC (some permissions) _ _
  rv_block mapped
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
