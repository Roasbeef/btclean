import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSigningRequest
import BtcLean.Impl.ISA.RV64.EngineWitnessProofHandler
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSingle

/-!
  # The flagged RV64 verifier returns to CHECKSIG

  Missing-output SINGLE supplies the digest for the selected signature.
  The verifier reads all three arguments and returns to the original
  opcode handler through its four measured epilogues.

  Checked claims:
  * Every permitted service frame returns the independent Boolean.
  * The handler retains its original engine, link and flag word.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r j : State} {sig hash : List UInt8}

variable {tx : Tx} {input : TxIn} {l n v g c : State} {scratch : Memory}

/-- Every choice of verifier scratch yields the same signature decision
in the actual CHECKSIG caller after the four checked returns. -/
theorem RemovalReached.handler
    (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p w y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (run : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (caller : ConstructorCaller m tx.body i input sig (Script.payToPubKeyHashScript hash) segments)
    (seq : PushSequence sig [signature, key]) (ok : q.regs 13 = 0)
    (removal : RemovalResult hash signature.data j l n)
    (entry : LegacyHashAt m tx.body i hash signature.data method j n v)
    (size : hash.length = 20) (last : signature.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32 = true)
    (missing : tx.body.outputs.val.length ≤ i)
    (returned : SingleReturned v g c) (fields : ConstructorView m c.mem flags i) :
    ProofOrigin m i signature key method a p j (btcdFlagArgument flags) ∧
      ∃ f, ProofAt j c f ∧ ProofRequest signature key f ∧
        proofVerdict f = keyHashSignature tx i hash signature.data key.data ∧
        ConstructorView m f.mem flags i ∧
        TxFixture.BodyAt f.mem (window 0 + 8) i tx.body ∧
        Core.Heap.Preserved live old 296 m f.mem ∧
        ∀ stack, ∃ resumed handler, ProofGrant stack f resumed ∧ ProofReturned resumed handler ∧
          ProofHandler a handler signature (keyHashSignature tx i hash signature.data key.data)
            (btcdFlagArgument flags) := by
  obtain ⟨origin, f, state, measured, agrees, seen, embedded, kept⟩ :=
    reached.request route back choice result parser verifier check run caller seq ok
      removal entry size last single missing returned fields
  refine ⟨origin, f, state, measured, agrees, seen, embedded, kept, fun stack => ?_⟩
  obtain ⟨_, base, rem⟩ := reached.path
  have arm := route.route.arm
  rw [ite_eq_left ok] at arm
  have saved := (route.copy.linksWith back.built back.record choice result.run verifier.path
    parser.path).2
  obtain ⟨resumed, reply⟩ := measured.grant stack
  obtain ⟨handler, ended⟩ := reply.returnsWith state rem origin base route.route
  exact ⟨resumed, handler, reply, ended,
    ended.handlerWith reply state rem base arm origin returned entry removal saved agrees⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
