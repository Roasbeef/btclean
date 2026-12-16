import BtcLean.Impl.ISA.RV64.EngineWitnessProofBuild
import BtcLean.Impl.ISA.RV64.EngineWitnessProofImages

/-!
  # The RV64 nil-cache dispatch at the checked signature packet

  Checked claims:
  * The actual receiver selects the engine and its zero cache word.
  * The callee receives the prepared record with a link to +210.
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

/-- The first continuation after the digest result enters checkSignature. -/
structure ProofDispatch (c e : State) : Prop where
  /-- Every intervening instruction belongs to the base verifier. -/
  trace : CheckedTrace permissions c e
  /-- The first call reaches the linked cache selector. -/
  pc : e.pc = btcdRV64CheckSignatureBase
  /-- The actual return is the base verifier's epilogue. -/
  link : e.regs 1 = btcdRV64BaseSigVerifierVerifyBase + 210
  /-- The same stack and goroutine remain active. -/
  caller : e.regs 2 = removalSP ∧ e.regs 27 = 0x6000
  /-- The nil cache and stack-local object are the two arguments. -/
  args : e.regs 10 = 0 ∧ e.regs 11 = proofRecord
  /-- The linked record stores describe the entire memory change. -/
  mem : e.mem = proofPrepared c.mem c.regs

/-- The engine's actual zero cache reaches the two-argument dispatcher
after the verifier loads the key, both DER headers and the digest. -/
theorem VerifierDigest.dispatch {msgBytes : List UInt8} (result : VerifierDigest u c msgBytes)
    (code : Loaded live old c.mem btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify
      (TextAccess permissions btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size))
    (saved : readLE c.mem (removalSP + 168) 8 = proofReceiver)
    (vm : readLE c.mem proofReceiver 8 = window 0)
    (cache : readLE c.mem (window 0 + 88) 8 = 0) :
    ∃ e, ProofDispatch c e := by
  obtain ⟨d, path, pc, sp, g, obj, receiver, mem⟩ := result.prepare code saved
  have frame : Framed c.mem d.mem proofRecord 104 := mem.symm ▸ proofPrepared_frame
  have engine := (frame _ _ (separate (by decide) (by decide) (by decide))).trans vm
  obtain ⟨e, step, target, link, top, thread, arg, dst, heap⟩ :=
    proofSubmit (path.mapped code.1 code.2.1.2) code.2.1 receiver
      ⟨by decide, readable (by decide)⟩ engine ⟨by decide, readable (by decide)⟩
  rw [← pc] at step
  rw [frame _ _ (separate (by decide) (by decide) (by decide)), cache] at arg
  exact ⟨e, path.trans step, target, link, ⟨top.trans sp, thread.trans g⟩,
    ⟨arg, dst.trans obj⟩, heap.trans mem⟩

/-- On missing-output SINGLE, the engine's actual zero cache reaches the two-argument dispatcher
after the verifier loads the key, both DER headers and the digest. -/
theorem SingleReturned.dispatch (result : SingleReturned u b c)
    (code : Loaded live old c.mem btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify
      (TextAccess permissions btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size))
    (saved : readLE c.mem (removalSP + 168) 8 = proofReceiver)
    (vm : readLE c.mem proofReceiver 8 = window 0)
    (cache : readLE c.mem (window 0 + 88) 8 = 0) :
    ∃ e, ProofDispatch c e :=
  result.verifier.dispatch code saved vm cache

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
