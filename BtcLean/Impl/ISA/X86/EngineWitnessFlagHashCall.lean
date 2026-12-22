import BtcLean.Impl.ISA.X86.EngineWitnessFlagScriptCode
import BtcLean.Impl.ISA.X86.EngineWitnessLegacyHashEntry
import BtcLean.Impl.ISA.X86.EngineWitnessFlagLayout
import BtcLean.Impl.ISA.Spend.ConstructorCaller

/-!
  # The flagged x86-64 call to calcSignatureHash

  The measured receiver supplies the engine pointer and hash type.
  Both scratch choices in removeSignature lead back to this receiver.
  The original constructor supplies the embedded transaction.

  Checked claims:
  * Both verifier fields survive the removal call and its stack frames.
  * Every removal return reaches the linked hash entry with the selected
    input, transaction, final signature byte and independent script code.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside)
open X86.NewEngine X86.Execute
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
    (parser : ParserCall m flags i signature key t p) (ok : q.regs 7 = 0) :
    LegacySite m i method j := by
  have start := route.route.arm
  rw [ite_eq_left ok] at start
  obtain ⟨x, step, call⟩ := reached.path
  have code : Core.Heap.Preserved live old 296 x.mem j.mem :=
    fun _ _ held gap => call.call.frame _ _ (outside (by decide) (by decide) held gap)
  have frame := call.frame step
  have ptr : r.regs 0 + 8 = resultSP + 432 := by rw [start.2.1]; decide
  have fields := (route.payload ok).2.2
  rw [ptr] at fields
  obtain ⟨engine, _, _, _, _, kind⟩ := fields
  rw [parser.engine] at engine
  refine ⟨reached.kept, call.arg.trans ptr, ?_, ?_, reached.fields.index, reached.fields.header,
    step.code.after code⟩
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans engine
  rw [frame _ _ (separate (by decide) (by decide) (by decide)), kind]
  exact BitVec.setWidth_setWidth_of_le method.toBitVec (by decide : 32 ≤ 64)

/-- Every allocation choice reaches calcSignatureHash with the original
transaction, index and hash byte, and with the computed signing script.
The selected flags remain available in the engine. -/
theorem RemovalReached.sign (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (seq : PushSequence sig [signature, key])
    (caller : ConstructorCaller m body i input sig (Script.payToPubKeyHashScript hash) segments)
    (size : hash.length = 20) (ok : q.regs 7 = 0) :
    RemovalScan hash signature j fun final =>
      ∃ next, LegacyHashAt m body i hash signature.data method j final next ∧
        ConstructorView m next.mem flags i := by
  have site := reached.site route parser ok
  have fit := caller.loader.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have code := installed caller.loader.valid fit caller.loader.sigSmall caller.loader.pkSmall
    caller.installed
  apply (reached.scan parser verifier seq code.2.1 size).continueWith
  rintro before final result ⟨_, fields, kept⟩
  obtain ⟨_, _, invoke⟩ := reached.path
  obtain ⟨next, call⟩ := result.hashCall site
  have seen : ConstructorView m next.mem flags i := by
    apply fields.after
    intro addr n read
    exact call.frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)))
  have tx := caller.embedded seen (transactionKept (kept.trans call.kept))
  exact ⟨next, result.enterHashWith invoke site call tx size, seen⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
