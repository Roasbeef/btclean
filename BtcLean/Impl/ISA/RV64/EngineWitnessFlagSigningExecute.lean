import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSigningHandler
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagTerminal
import BtcLean.Impl.ISA.RV64.EngineWitnessProofPublished
import BtcLean.Impl.ISA.RV64.EngineWitnessProofOutcome

/-!
  # The flagged RV64 Execute return for missing-output SINGLE

  The measured verifier result selects either the allocated byte or
  the nil slice. The public caller observes the same Boolean after the
  final pop, including the error conversion on the negative branch.

  Checked claims:
  * The original call and all three scratch choices stay linked.
  * Both outcomes retire the measured return and leave depth zero.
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

/-- Missing-output SINGLE returns the selected Script verdict through
the public Execute epilogue. Every other mode retains the signing cut. -/
def SigningExecuted (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (sig hash : List UInt8) (signature key : Script.Token) (method : UInt8) (verdict : Bool)
    (a j v : State) : Prop :=
  if Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    ∃ start request, SigningCut v start 84 ∧ SingleRequest start request ∧
      ∀ scratch, ∃ grant c, SingleGrant scratch request grant ∧ SingleReturned v grant c ∧
        ShaReply.argument c.mem (c.regs 10) (c.regs 11) =
          (Script.Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes ∧
        ConstructorView m c.mem flags i ∧ TxFixture.BodyAt c.mem (window 0 + 8) i tx.body ∧
        Core.Heap.Preserved live old 296 m c.mem ∧
        ∃ f, ProofAt j c f ∧ ProofRequest signature key f ∧ proofVerdict f = verdict ∧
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
  else SigningBranch m flags tx i hash signature method v

/-- Each permitted digest, verifier and result allocation reply
leads to the selected Boolean when SINGLE has no matching output.
The other modes still reach their measured script filter. -/
theorem RemovalReached.execute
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
    (mode : SigningBranch m flags tx i hash signature method v)
    {verdict : Bool} (agrees : verdict = keyHashSignature tx i hash signature.data key.data) :
    SigningExecuted m flags tx i sig hash signature key method verdict a j v := by
  rw [agrees]
  unfold SigningExecuted
  split
  next missing =>
    rw [SigningBranch, ite_eq_left missing] at mode
    obtain ⟨start, request, cut, ask, go⟩ := mode
    refine ⟨start, request, cut, ask, fun scratch => ?_⟩
    obtain ⟨grant, hashed, answer, returned, bytes, seen, embedded, kept⟩ := go scratch
    have images := (installed caller.loader.valid
      (caller.loader.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21))
      caller.loader.sigSmall caller.loader.pkSmall caller.installed).2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
    obtain ⟨_, f, state, measured, decision, view, body, saved, respond⟩ :=
      reached.handler route back choice result parser verifier check run caller seq ok
        removal entry size last missing.1 missing.2 returned seen
    refine ⟨grant, hashed, answer, returned, bytes, seen, embedded, kept,
      f, state, measured, decision, view, body, saved, fun stack => ?_⟩
    obtain ⟨resumed, handler, reply, ended, entered⟩ := respond stack
    refine ⟨resumed, handler, reply, ended, entered, fun fresh => ?_⟩
    obtain ⟨e, stored, final, source, step⟩ := entered.publishWith
      (btcdFlagArgument_nullFailRV64 flags) call check.loaded images size fresh
    obtain ⟨out, outcome⟩ := step.finishWith images size
    refine ⟨e, stored, final, out, source, step, outcome, ?_⟩
    obtain ⟨_, _, _, _, returnedToCaller, _⟩ := outcome
    exact returnedToCaller.2.2.2.2.2.2
  next => exact mode

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
