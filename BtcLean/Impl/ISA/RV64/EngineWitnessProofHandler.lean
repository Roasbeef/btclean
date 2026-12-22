import BtcLean.Impl.ISA.RV64.EngineWitnessProofReturn

/-!
  # RV64 CHECKSIG resumes with the measured decision

  Checked claims:
  * The handler recovers its original engine pointer, signature length and link.
  * The checked return value agrees with the independent Boolean.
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

variable {r t1 s1 : State} {verdict : Bool}

/-- All state needed by CHECKSIG after the four returns belongs
to the actual engine in which both parser inputs were popped. -/
structure ProofHandler (a y : State) (signature : Script.Token) (verdict : Bool)
    (bits : Word := 0) : Prop where
  /-- The handler is poised to reload the length and receiver. -/
  pc : y.pc = btcdRV64OpcodeCheckSigBase + 2048
  /-- The verifier restored the stack. -/
  caller : y.regs 2 = checkSigSP ∧ y.regs 27 = 0x6000
  /-- The actual returned low byte encodes the Script result. -/
  bit : y.regs 10 = parseBit verdict
  /-- The earlier engine, empty stack and outer frames are live. -/
  outer : SigOrigin a y bits
  /-- The original handler link survives inside its frame. -/
  link : readLE y.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760
  /-- The two words reloaded next are the original arguments. -/
  saved : readLE y.mem (checkSigSP + 1096) 8 = window 0 ∧
    readLE y.mem (checkSigSP + 360) 8 = word signature.data.length

/-- The two spills survive verifier construction, removal and all four returns. -/
theorem ProofReturned.saved (done : ProofReturned s y) (grant : ProofGrant scratch g s)
    (state : ProofAt j c g) (rem : RemovalCall m h signature t x j) (base : LegacyMethod r x)
    (call : SigVerifierCall z r)
    (original : readLE z.mem (checkSigSP + 1096) 8 = window 0 ∧
      readLE z.mem (checkSigSP + 360) 8 = word signature.data.length) :
    readLE y.mem (checkSigSP + 1096) 8 = window 0 ∧
      readLE y.mem (checkSigSP + 360) 8 = word signature.data.length := by
  obtain ⟨_, _, dispatch, route, invoke⟩ := state.path
  obtain ⟨_, _, _, _, _, same⟩ := call
  have outside := grant.frame
  have first := rem.frame
  have next := base.frame
  have earlier := invoke.frame dispatch route
  have upper := state.upper
  unfold Framed at outside first next earlier
  unfold ProofUpper at upper
  rw [done.mem]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [outside, earlier]
  simp (disch := decide) only [upper]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [first, next, same]
  exact original

/-- Every private scratch choice reaches the same active CHECKSIG engine
with the computed decision and its two caller-owned words intact. -/
theorem ProofReturned.handlerFor {bits : Word} {msgBytes : List UInt8}
    (done : ProofReturned s y)
    (grant : ProofGrant scratch g s)
    (state : ProofAt j c g) (rem : RemovalCall m h signature t x j) (base : LegacyMethod r x)
    (call : SigVerifierCall z r) (origin : ProofOrigin m i signature key method a t j bits)
    (ret : VerifierDigest u c msgBytes)
    (entry : LegacyHashAt m body i h signature.data method j t1 u)
    (removal : RemovalResult h signature.data j s1 t1)
    (original : readLE z.mem (checkSigSP + 1096) 8 = window 0 ∧
      readLE z.mem (checkSigSP + 360) 8 = word signature.data.length)
    (agrees : proofVerdict g = verdict) : ProofHandler a y signature verdict bits := by
  have held := state.retainedOf ret entry removal
  have locals := SigLocals.frame grant.frame (by decide) (by decide)
  have keep : SigRetained j.mem y.mem := done.mem.symm ▸ held.trans locals.retained
  refine ⟨done.pc, done.caller, ?_, origin.outer.afterProofWith keep, ?_,
    done.saved grant state rem base call original⟩
  · rw [done.bit, grant.bit, agrees]
  rw [done.mem]
  exact (grant.links state rem).2.2.2.2

/-- Every clear-flag caller resumes with the same measured decision. -/
theorem ProofReturned.handlerOf {msgBytes : List UInt8}
    (done : ProofReturned s y) (grant : ProofGrant scratch g s)
    (state : ProofAt j c g) (rem : RemovalCall m h signature t x j) (base : LegacyMethod r x)
    (call : SigVerifierCall z r) (origin : ProofOrigin m i signature key method a t j)
    (ret : VerifierDigest u c msgBytes)
    (entry : LegacyHashAt m body i h signature.data method j t1 u)
    (removal : RemovalResult h signature.data j s1 t1)
    (original : readLE z.mem (checkSigSP + 1096) 8 = window 0 ∧
      readLE z.mem (checkSigSP + 360) 8 = word signature.data.length)
    (agrees : proofVerdict g = verdict) : ProofHandler a y signature verdict :=
  done.handlerFor grant state rem base call origin ret entry removal original agrees

/-- On missing-output SINGLE, every private scratch choice reaches the same active CHECKSIG engine
with the computed decision and its two caller-owned words intact. -/
theorem ProofReturned.handlerWith {bits : Word} (done : ProofReturned s y)
    (grant : ProofGrant scratch g s)
    (state : ProofAt j c g) (rem : RemovalCall m h signature t x j) (base : LegacyMethod r x)
    (call : SigVerifierCall z r) (origin : ProofOrigin m i signature key method a t j bits)
    (ret : SingleReturned u b c) (entry : LegacyHashAt m body i h signature.data method j t1 u)
    (removal : RemovalResult h signature.data j s1 t1)
    (original : readLE z.mem (checkSigSP + 1096) 8 = window 0 ∧
      readLE z.mem (checkSigSP + 360) 8 = word signature.data.length)
    (agrees : proofVerdict g = verdict) : ProofHandler a y signature verdict bits :=
  done.handlerFor grant state rem base call origin ret.verifier entry removal original agrees

/-- The clear-flag exceptional signing path restores CHECKSIG. -/
theorem ProofReturned.handler (done : ProofReturned s y) (grant : ProofGrant scratch g s)
    (state : ProofAt j c g) (rem : RemovalCall m h signature t x j) (base : LegacyMethod r x)
    (call : SigVerifierCall z r) (origin : ProofOrigin m i signature key method a t j)
    (ret : SingleReturned u b c) (entry : LegacyHashAt m body i h signature.data method j t1 u)
    (removal : RemovalResult h signature.data j s1 t1)
    (original : readLE z.mem (checkSigSP + 1096) 8 = window 0 ∧
      readLE z.mem (checkSigSP + 360) 8 = word signature.data.length)
    (agrees : proofVerdict g = verdict) : ProofHandler a y signature verdict :=
  done.handlerWith grant state rem base call origin ret entry removal original agrees

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
