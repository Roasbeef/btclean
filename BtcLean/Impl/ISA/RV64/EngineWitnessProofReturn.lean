import BtcLean.Impl.ISA.RV64.EngineWitnessProofKept

/-!
  # The verified RV64 Boolean returns to CHECKSIG

  Checked claims:
  * The three saved links and both enclosing links survive the verification response.
  * All four epilogues return the primitive value to +2048.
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

variable {r : State}

/-- The four epilogues following the signature decision, in order. -/
structure ProofReturned (s y : State) : Prop where
  /-- Each return consumes the preceding linked state. -/
  path : ∃ v w b,
    ProofExit s v (btcdRV64CheckSignatureBase + 54) proofSP ∧
    ProofExit v w (btcdRV64BaseSigVerifierVerifyBase + 210) removalSP ∧
    ProofExit w b (btcdRV64SigVerifierVerifyBase + 68) methodSP ∧
    ProofExit b y (btcdRV64OpcodeCheckSigBase + 2048) checkSigSP
  /-- The verifier returns to the actual opcode. -/
  pc : y.pc = btcdRV64OpcodeCheckSigBase + 2048
  /-- The handler receives its own stack and goroutine. -/
  caller : y.regs 2 = checkSigSP ∧ y.regs 27 = 0x6000
  /-- No intervening store changes the verification result. -/
  mem : y.mem = s.mem
  /-- The returned word is unchanged. -/
  bit : y.regs 10 = s.regs 10

/-- The caller's real stack provides the four helper links and the
outer dispatcher link after each permitted service response. -/
theorem ProofGrant.links (grant : ProofGrant scratch g s) (state : ProofAt j c g)
    (rem : RemovalCall m h signature t x j) :
    readLE s.mem cryptoSP 8 = btcdRV64CheckSignatureBase + 54 ∧
    readLE s.mem proofSP 8 = btcdRV64BaseSigVerifierVerifyBase + 210 ∧
    readLE s.mem removalSP 8 = btcdRV64SigVerifierVerifyBase + 68 ∧
    readLE s.mem methodSP 8 = btcdRV64OpcodeCheckSigBase + 2048 ∧
    readLE s.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 := by
  obtain ⟨e, f, dispatch, route, invoke⟩ := state.path
  have held := grant.frame
  have earlier := invoke.frame dispatch route
  have upper := state.upper
  unfold Framed at held earlier
  unfold ProofUpper at upper
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [grant.saved, invoke.mem, Scan.read_eight]
  · rw [held _ _ (separate (by decide) (by decide) (by decide)), invoke.mem,
      DisjointRead.read_store, route.mem, Scan.read_eight]
    exact separate (by decide) (by decide) (by decide)
  · exact (held _ _ (separate (by decide) (by decide) (by decide))).trans state.wrapper
  · rw [held _ _ (separate (by decide) (by decide) (by decide)),
      earlier _ _ (separate (by decide) (by decide) (by decide)),
      upper _ _ (by decide) (by decide), rem.handler]
  rw [held _ _ (separate (by decide) (by decide) (by decide)),
    earlier _ _ (separate (by decide) (by decide) (by decide)),
    upper _ _ (by decide) (by decide), rem.dispatch]

/-- The actual return value reaches CHECKSIG through the checker,
cache selector, base verifier and signature wrapper. -/
theorem ProofGrant.returnsWith {bits : Word} (grant : ProofGrant scratch g s)
    (state : ProofAt j c g)
    (rem : RemovalCall m h signature t x j)
    (origin : ProofOrigin m i signature key method a t j bits)
    (base : LegacyMethod r x) (route : Routed z r) :
    ∃ y, ProofReturned s y := by
  obtain ⟨first, second, third, fourth, _⟩ := grant.links state rem
  have kept := state.kept.trans grant.kept
  have wrap := route.code.verify.after ((base.kept.trans rem.kept).trans kept)
  obtain ⟨v, e⟩ := ProofExit.check (state.helper.after grant.kept) grant.pc grant.caller.1 first
  obtain ⟨w, f⟩ := ProofExit.dispatch (s := v)
    (by rw [e.mem]; exact (rem.code 7 rfl).after kept)
    e.target e.stack (by rw [e.mem]; exact second)
  obtain ⟨b, d⟩ := ProofExit.base (s := w)
    (by rw [f.mem, e.mem]; exact origin.site.code.after kept)
    f.target f.stack (by rw [f.mem, e.mem]; exact third)
  obtain ⟨y, l⟩ := ProofExit.wrapper (s := b)
    (by rw [d.mem, f.mem, e.mem]; exact wrap)
    d.target d.stack (by rw [d.mem, f.mem, e.mem]; exact fourth)
  refine ⟨y, ⟨v, w, b, e, f, d, l⟩, l.target, ⟨l.stack, ?_⟩, ?_, ?_⟩
  · rw [l.thread, d.thread, f.thread, e.thread, grant.caller.2]
  · rw [l.mem, d.mem, f.mem, e.mem]
  rw [l.result, d.result, f.result, e.result]

/-- The clear-flag verifier follows the same four linked returns. -/
theorem ProofGrant.returns (grant : ProofGrant scratch g s) (state : ProofAt j c g)
    (rem : RemovalCall m h signature t x j)
    (origin : ProofOrigin m i signature key method a t j)
    (base : LegacyMethod r x) (route : Routed z r) :
    ∃ y, ProofReturned s y :=
  grant.returnsWith state rem origin base route

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
