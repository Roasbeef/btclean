import BtcLean.Impl.ISA.RV64.EngineWitnessFlagDigestAnswer

/-!
  # The RV64 verifier and its public return

  The verifier consumes the measured digest. Both the return from the
  crypto service and the final stack write use the installed image.

  Checked claims:
  * The error interface at the original caller reports the verifier verdict.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- The verifier receives the original key and signature body with the
computed signing digest. Its reply reaches the named public caller. -/
def DigestObserved (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (sig hash : List UInt8) (signature key : Script.Token) (method : UInt8)
    (verdict : Bool) (a j c out : State) : Prop :=
  let digest := (Script.Sighash.legacy (keyHashCode hash signature.data)
    tx i method.toUInt32).bytes
  ∃ f, ProofAt j c f ∧ ProofRequest signature key f digest ∧ proofVerdict f = verdict ∧
    ConstructorView m f.mem flags i ∧ TxFixture.BodyAt f.mem (window 0 + 8) i tx.body ∧
    Core.Heap.Preserved live old 296 m f.mem ∧
    ∃ resumed handler,
      ProofGrant m f resumed ∧ ProofReturned resumed handler ∧
      ProofHandler a handler signature verdict (btcdFlagArgument flags) ∧
      ∃ e stored last,
        ProofSource signature verdict m a handler e (btcdFlagArgument flags) ∧
        ProofStep m i sig hash verdict a e stored last
          (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) ∧
        ProofOutcome m verdict last out ∧ (out.regs 10 == 0) = verdict

/-- The selected verifier and stack replies return the Script bit at
the public Execute caller. -/
theorem DigestAnswer.observe {key : Token} {ok : Bool} {c : State}
    (run : DigestAnswer m flags tx i sig hash signature key method ok a j c) :
    ∃ out, DigestObserved m flags tx i sig hash signature key method ok a j c out ∧
      out.pc = 0x5000 ∧ (out.regs 10 == 0) = ok := by
  obtain ⟨f, called, inputs, reply, view, body, kept, answers⟩ := run
  obtain ⟨resumed, handler, grant, back, held, returns⟩ := answers m
  obtain ⟨e, stored, last, out, source, step, observed, verdict⟩ := returns m
  have ⟨_, _, _, _, ret, _⟩ := observed
  exact ⟨out, ⟨f, called, inputs, reply, view, body, kept, resumed, handler, grant, back,
    held, e, stored, last, source, step, observed, verdict⟩, ret.1, verdict⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
