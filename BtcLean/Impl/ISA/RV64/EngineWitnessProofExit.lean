import BtcLean.Impl.ISA.RV64.EngineWitnessProofGrant
import BtcLean.Impl.ISA.RV64.ExecuteProofReturn

/-!
  # The four checked returns from RV64 signature verification

  Checked claims:
  * Each helper reloads its own saved link and restores its own frame.
  * The result register and memory are unchanged on all four exits.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The signed verification path passes a single returned bit through
each checked epilogue with its original caller and unchanged memory. -/
structure ProofExit (s t : State) (pc sp : Word) : Prop where
  /-- The epilogue ends with the linked return instruction. -/
  trace : Returns permissions s (· = t)
  /-- The destination is the measured continuation. -/
  target : t.pc = pc
  /-- The frame is restored in the original goroutine. -/
  stack : t.regs 2 = sp
  /-- The active goroutine is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- No stores occur in these exits. -/
  mem : t.mem = s.mem
  /-- The result register survives the return. -/
  result : t.regs 10 = s.regs 10

/-- The checked VerifySigCheck return preserves the measured verification bit. -/
theorem ProofExit.check
    (code : ProofCode s.mem btcdRV64VerifySigCheckBase btcdRV64VerifySigCheck)
    (pc : s.pc = btcdRV64VerifySigCheckBase + 106) (top : s.regs 2 = cryptoSP)
    (link : readLE s.mem cryptoSP 8 = btcdRV64CheckSignatureBase + 54) :
    ∃ t, ProofExit s t (btcdRV64CheckSignatureBase + 54) proofSP := by
  obtain ⟨last, t, run, decoded, exit, target, stack, thread, mem, result⟩ :=
    proofLeaveCheck code.1 code.2.1 top link (by decide) ⟨by decide, readable (by decide)⟩
  rw [← pc] at run
  exact ⟨t, ⟨last, t, run, decoded, exit, rfl⟩, target, stack, thread, mem, result⟩

/-- The checked CheckSignature return preserves the measured verification bit. -/
theorem ProofExit.dispatch
    (code : ProofCode s.mem btcdRV64CheckSignatureBase btcdRV64CheckSignature)
    (pc : s.pc = btcdRV64CheckSignatureBase + 54) (top : s.regs 2 = proofSP)
    (link : readLE s.mem proofSP 8 = btcdRV64BaseSigVerifierVerifyBase + 210) :
    ∃ t, ProofExit s t (btcdRV64BaseSigVerifierVerifyBase + 210) removalSP := by
  obtain ⟨last, t, run, decoded, exit, target, stack, thread, mem, result⟩ :=
    proofLeaveDispatch code.1 code.2.1 top link (by decide) ⟨by decide, readable (by decide)⟩
  rw [← pc] at run
  exact ⟨t, ⟨last, t, run, decoded, exit, rfl⟩, target, stack, thread, mem, result⟩

/-- The checked BaseSigVerifierVerify return preserves the measured verification bit. -/
theorem ProofExit.base
    (code : ProofCode s.mem btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify)
    (pc : s.pc = btcdRV64BaseSigVerifierVerifyBase + 210) (top : s.regs 2 = removalSP)
    (link : readLE s.mem removalSP 8 = btcdRV64SigVerifierVerifyBase + 68) :
    ∃ t, ProofExit s t (btcdRV64SigVerifierVerifyBase + 68) methodSP := by
  obtain ⟨last, t, run, decoded, exit, target, stack, thread, mem, result⟩ :=
    proofLeaveBase code.1 code.2.1 top link (by decide) ⟨by decide, readable (by decide)⟩
  rw [← pc] at run
  exact ⟨t, ⟨last, t, run, decoded, exit, rfl⟩, target, stack, thread, mem, result⟩

/-- The checked SigVerifierVerify return preserves the measured verification bit. -/
theorem ProofExit.wrapper
    (code : ProofCode s.mem btcdRV64SigVerifierVerifyBase btcdRV64SigVerifierVerify)
    (pc : s.pc = btcdRV64SigVerifierVerifyBase + 68) (top : s.regs 2 = methodSP)
    (link : readLE s.mem methodSP 8 = btcdRV64OpcodeCheckSigBase + 2048) :
    ∃ t, ProofExit s t (btcdRV64OpcodeCheckSigBase + 2048) checkSigSP := by
  obtain ⟨last, t, run, decoded, exit, target, stack, thread, mem, result⟩ :=
    proofLeaveWrapper code.1 code.2.1 top link (by decide) ⟨by decide, readable (by decide)⟩
  rw [← pc] at run
  exact ⟨t, ⟨last, t, run, decoded, exit, rfl⟩, target, stack, thread, mem, result⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
