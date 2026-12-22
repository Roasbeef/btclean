import BtcLean.Impl.ISA.RV64.VerifyKeyHashEncodings

/-!
  # Dispatch to the RV64 transaction signature checker

  The checker address is an argument of VerifyScript. EvalChecksig
  loads the actual address point from this object, then loads the
  first relocated method and calls it with the two original vectors.

  Checked claims:
  * callChecker checks the two memory loads, argument order and indirect link.
  * Encoded.dispatch reaches the pinned method from the composed encoding calls.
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

/-- The checker receives the original flag word and all three
operands at the mapped method entry. -/
def CheckerArgsWith (array : Word) (q : Nat → Word) (bits : Word) : Prop :=
  q 1 = coreRV64EvalCheckSigBase + 530 ∧ q 10 = 0x4800 ∧
    q 11 = array ∧ q 12 = array + 24 ∧ q 13 = checkFrame + 56 ∧ q 14 = 0 ∧
    q 24 = 1 ∧ CheckLive array q bits

/-- The transaction checker receives the original object, signature
and key vectors, the inline script code and the base version. -/
def CheckerArgs (array : Word) (q : Nat → Word) : Prop :=
  CheckerArgsWith array q 0

/-- The linked indirect call loads its function pointer through the
actual checker and reaches CheckECDSASignature with both stack vectors. -/
theorem callChecker
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q) (ok : q 10 = 1)
    (vptr : readLE m 0x4800 8 = coreRV64TransactionCheckerVTableBase + 16)
    (method : readLE m (coreRV64TransactionCheckerVTableBase + 16) 8 =
      coreRV64CheckECDSASignatureBase) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 508, q, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase ∧ CheckerArgs array t.regs ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [ok, ite_eq_right (by decide)]
  rv_window mapped ex
  obtain ⟨top, version, flags, sig, pub, guard, err, dst, checker⟩ := live
  rw [checker, top]
  erw [vptr, method]
  exact ⟨access (by decide), access (by decide), _, .refl, rfl,
    ⟨rfl, rfl, sig, pub, rfl, version, rfl,
      ⟨top, version, flags, sig, pub, guard, err, dst, checker⟩⟩, ⟨rfl, rfl⟩, rfl⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The true returns of both encoding calls supply the checker
entry with the same script and the two owned input vectors. -/
theorem Encoded.dispatch (h : Encoded hash signature key ptr address array r s t)
    (size : hash.length = 20) :
    CheckedArrives permissions t (fun u =>
      u.pc = coreRV64CheckECDSASignatureBase ∧ CheckerArgs array u.regs ∧ u.mem = t.mem ∧
      GlobalRegs t.regs u.regs ∧
      CodeMemory hash signature key ptr address array r u.mem) := by
  have code := h.memory.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  obtain ⟨vptr, method, _⟩ := h.memory.image.checker size
  obtain ⟨u, steps, pc, args, fixed, mem⟩ :=
    callChecker code (executable .checkSig (by decide +kernel)) h.live h.ok vptr method
  rw [← h.pc] at steps
  exact ⟨u, steps, pc, args, mem, fixed, mem.symm ▸ h.memory⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
