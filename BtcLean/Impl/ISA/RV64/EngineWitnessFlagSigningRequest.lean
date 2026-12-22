import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSigningDispatch
import BtcLean.Impl.ISA.RV64.EngineWitnessProofRequest
import BtcLean.Impl.ISA.Spend.ScriptCrypto

/-!
  # The flagged RV64 exceptional signing request

  The method byte selects missing-output SINGLE. The linked
  ECDSA call consumes the original key, the signature without that
  final byte, and the 32-byte digest measured at the signing return.

  Checked claims:
  * The real caller satisfies the scoped verifier's request checks.
  * Reading the three actual arguments yields the independent P2PKH
    signature result for the selected transaction.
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

/-- The actual ECDSA request uses the original public key and signature
prefix. Its memory-based verifier computes the independent selected
signature check on the missing-output SINGLE path. -/
theorem RemovalReached.request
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
        Core.Heap.Preserved live old 296 m f.mem := by
  obtain ⟨origin, f, state, seen, embedded, kept⟩ :=
    reached.dispatch route back choice result parser verifier check run caller seq ok
      removal entry returned fields
  have request := state.requestWith returned origin
  refine ⟨origin, f, state, request, ?_, seen, embedded, kept⟩
  rw [keyHashSignature_code size last, Script.Sighash.legacy_single_bug _ _ single missing]
  exact ScriptCrypto.verify_reads request.keyBytes request.derBytes request.digest

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
