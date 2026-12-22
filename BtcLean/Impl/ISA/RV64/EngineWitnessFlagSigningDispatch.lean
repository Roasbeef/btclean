import BtcLean.Impl.ISA.RV64.EngineWitnessFlagCache

/-!
  # The flagged RV64 exceptional digest reaches ECDSAVerify

  The checked nil cache selects the direct verifier. The checker
  record and linked selector calls preserve the engine and transaction.

  Checked claims:
  * The measured digest return reaches the actual primitive entry.
  * The callee retains the selected flags, input and live transaction.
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

variable {body : TxBody} {input : TxIn} {l n v g c : State} {scratch : Memory}

/-- The selected caller's own nil cache routes the exceptional digest
through the linked check methods to the actual ECDSA primitive. -/
theorem RemovalReached.dispatch
    (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p w y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (run : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (caller : ConstructorCaller m body i input sig (Script.payToPubKeyHashScript hash) segments)
    (seq : PushSequence sig [signature, key]) (ok : q.regs 13 = 0)
    (removal : RemovalResult hash signature.data j l n)
    (entry : LegacyHashAt m body i hash signature.data method j n v)
    (returned : SingleReturned v g c) (fields : ConstructorView m c.mem flags i) :
    ProofOrigin m i signature key method a p j (btcdFlagArgument flags) ∧
      ∃ f, ProofAt j c f ∧ ConstructorView m f.mem flags i ∧
        TxFixture.BodyAt f.mem (window 0 + 8) i body ∧
        Core.Heap.Preserved live old 296 m f.mem := by
  have origin := reached.proofOrigin route back choice result parser verifier check run seq ok
  have fit := caller.loader.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have images := installed caller.loader.valid fit caller.loader.sigSmall caller.loader.pkSmall
    caller.installed
  obtain ⟨_, _, rem⟩ := reached.path
  obtain ⟨f, state⟩ := returned.presentWith entry removal origin rem (proofInstalledIn images.1)
  obtain ⟨_, _, dispatch, select, invoke⟩ := state.path
  have kept := reached.kept.trans state.kept
  have seen : ConstructorView m f.mem flags i := by
    apply fields.after
    intro addr width read
    exact invoke.frame dispatch select _ _ (read.apart
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)))
  exact ⟨origin, f, state, seen, caller.embedded seen (transactionKept kept), kept⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
