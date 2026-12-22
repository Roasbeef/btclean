import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSigningExecute

/-!
  # The RV64 signature verdict from a measured digest

  The verifier consumes the key, shortened signature and digest from
  the actual calls. The opcode handler publishes the returned bit
  under the original consensus flag word.

  Checked claims:
  * The signature request contains the computed legacy digest.
  * Every service reply returns the specified verdict through Execute.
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

/-- The three measured slices yield the signature decision and every
resumption of the public caller returns that bit. -/
def DigestAnswer (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (sig hash : List UInt8) (signature key : Script.Token) (method : UInt8)
    (verdict : Bool) (a j c : State) : Prop :=
  let digest := (Script.Sighash.legacy (keyHashCode hash signature.data)
    tx i method.toUInt32).bytes
  ∃ f, ProofAt j c f ∧ ProofRequest signature key f digest ∧ proofVerdict f = verdict ∧
    ConstructorView m f.mem flags i ∧ TxFixture.BodyAt f.mem (window 0 + 8) i tx.body ∧
    Core.Heap.Preserved live old 296 m f.mem ∧
    ∀ stack, ∃ resumed handler,
      ProofGrant stack f resumed ∧ ProofReturned resumed handler ∧
      ProofHandler a handler signature verdict (btcdFlagArgument flags) ∧
      ∀ fresh, ∃ e stored last out,
        ProofSource signature verdict fresh a handler e (btcdFlagArgument flags) ∧
        ProofStep m i sig hash verdict a e stored last
          (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) ∧
        ProofOutcome m verdict last out ∧ (out.regs 10 == 0) = verdict

/-- Any returned digest of the selected signing message leads to the
specified per-input result for every scratch and result allocation. -/
theorem RemovalReached.answerDigest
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
    (returned : VerifierDigest v c (Script.Sighash.legacy (keyHashCode hash signature.data)
      tx i method.toUInt32).bytes) (fields : ConstructorView m c.mem flags i) :
    DigestAnswer m flags tx i sig hash signature key method
      (keyHashSignature tx i hash signature.data key.data) a j c := by
  have origin := reached.proofOrigin route back choice result parser verifier check run seq ok
  have fit := caller.loader.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨linked, images, _⟩ := installed caller.loader.valid fit caller.loader.sigSmall
    caller.loader.pkSmall caller.installed
  obtain ⟨_, base, rem⟩ := reached.path
  obtain ⟨f, state⟩ := returned.presentWith entry removal origin rem (proofInstalledIn linked)
  have measured := state.requestFor returned origin
  have agrees : proofVerdict f = keyHashSignature tx i hash signature.data key.data := by
    rw [keyHashSignature_code size last]
    exact ScriptCrypto.verify_reads measured.keyBytes measured.derBytes measured.digest
  have kept := reached.kept.trans state.kept
  have seen : ConstructorView m f.mem flags i := by
    obtain ⟨_, _, dispatch, select, invoke⟩ := state.path
    apply fields.after
    intro addr width read
    exact invoke.frame dispatch select _ _ (read.apart
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)))
  refine ⟨f, state, measured, agrees, seen, caller.embedded seen (transactionKept kept),
    kept, fun stack => ?_⟩
  have arm := route.route.arm
  rw [ite_eq_left ok] at arm
  have saved := (route.copy.linksWith back.built back.record choice result.run verifier.path
    parser.path).2
  obtain ⟨resumed, reply⟩ := measured.grantOf stack (measured.acceptOf stack)
  obtain ⟨handler, ended⟩ := reply.returnsWith state rem origin base route.route
  have entered := ended.handlerFor reply state rem base arm origin returned entry removal
    saved agrees
  refine ⟨resumed, handler, reply, ended, entered, fun fresh => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨e, stored, final, source, step⟩ := entered.publishWith
    (btcdFlagArgument_nullFailRV64 flags) call check.loaded images size fresh
  obtain ⟨out, outcome⟩ := step.finishWith images size
  refine ⟨e, stored, final, out, source, step, outcome, ?_⟩
  obtain ⟨_, _, _, _, returnedToCaller, _⟩ := outcome
  exact returnedToCaller.2.2.2.2.2.2

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
