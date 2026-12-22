import BtcLean.Impl.ISA.RV64.EngineWitnessFlagScriptCode
import BtcLean.Impl.ISA.RV64.EngineWitnessLegacyHashEntry
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagLayout
import BtcLean.Impl.ISA.Spend.ConstructorCaller

/-!
  # The flagged RV64 call to calcSignatureHash

  The measured receiver supplies the engine pointer and hash type.
  Both scratch choices in removeSignature lead back to this receiver.
  The original constructor supplies the embedded transaction.

  Checked claims:
  * Both verifier fields survive the removal call and its stack frames.
  * Every removal return reaches the linked hash entry with the selected
    input, transaction, final signature byte and independent script code.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r j : State} {sig hash : List UInt8}

variable {body : TxBody} {input : TxIn}

/-- The verifier retains the engine and the hash byte that the
caller reloads after the scan. -/
theorem RemovalReached.site (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (parser : ParserCall m flags i signature key t p) (ok : q.regs 13 = 0) :
    LegacySite m i method j := by
  have start := route.route.arm
  rw [ite_eq_left ok] at start
  obtain ⟨x, step, call⟩ := reached.path
  obtain ⟨_, vm, _, _, _, _, kind⟩ := route.payload ok
  rw [start.2.2.2.2.1, parser.engine] at vm
  rw [start.2.2.2.2.1] at kind
  refine ⟨reached.kept, ?_, ?_, ?_, reached.fields.index, reached.fields.header,
    step.code.after call.kept⟩
  · rw [call.saved, step.receiver, start.2.2.2.2.1]
    decide
  · rw [call.frame, step.frame]
    · exact vm
    all_goals exact separate (by decide) (by decide) (by decide)
  rw [call.frame, step.frame]
  · exact kind
  all_goals exact separate (by decide) (by decide) (by decide)

/-- Every allocation choice reaches calcSignatureHash with the original
transaction, index and hash byte, and with the computed signing script.
The selected flags remain available in the engine. -/
theorem RemovalReached.sign (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (parser : ParserCall m flags i signature key t p)
    (caller : ConstructorCaller m body i input sig (Script.payToPubKeyHashScript hash) segments)
    (size : hash.length = 20) (ok : q.regs 13 = 0) :
    RemovalScan hash signature j fun final =>
      ∃ next, LegacyHashAt m body i hash signature.data method j final next ∧
        ConstructorView m next.mem flags i := by
  have site := reached.site route parser ok
  have fit := caller.loader.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have code := installed caller.loader.valid fit caller.loader.sigSmall caller.loader.pkSmall
    caller.installed
  apply (reached.scan code.2.1 size).continueWith
  rintro before final result ⟨_, fields, kept⟩
  have tx := caller.embedded fields (transactionKept kept)
  obtain ⟨next, atCall⟩ := result.enterHashWith site tx
    (signingInstalledIn (signingPlacedIn code.1))
  refine ⟨next, atCall, ?_⟩
  rw [atCall.mem]
  exact fields

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
