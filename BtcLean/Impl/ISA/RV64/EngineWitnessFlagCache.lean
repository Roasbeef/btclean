import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSingle
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagView
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagTerminal
import BtcLean.Impl.ISA.RV64.EngineWitnessProofAt

/-!
  # The RV64 nil cache on the verifier path

  The constructor's signature cache is nil. The intervening script
  execution, parser and verifier copies preserve that exact slot.

  Checked claims:
  * The selected constructor supplies the nil pointer at offset 88.
  * The measured verifier sees the same cache word after both calls.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r j : State} {sig hash : List UInt8}

/-- The successful constructor writes the nil signature cache into
the same engine that reaches CHECKSIG. -/
theorem ReachedCheckSig.noCache
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (run : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s) :
    readLE a.mem (window 0 + 88) 8 = 0 := by
  obtain ⟨_, _, _, _, success⟩ := run
  have bytes := (returnedFrame success).bytes
  rw [check.fixed _ _ (RV64.EngineWitness.KeyHash.prefixFixed 88 8 (by decide)),
    bytes.read 88 8 (by decide)]
  simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores, scriptsModel,
    DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field, Scan.read_eight]
  all_goals rfl

/-- The original dispatcher, engine, caches and parser slices are still
available in the base method's actual removal frame. -/
theorem RemovalReached.proofOrigin (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p w y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (run : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (seq : PushSequence sig [signature, key]) (ok : q.regs 13 = 0) :
    ProofOrigin m i signature key method a p j (btcdFlagArgument flags) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨x, base, rem⟩ := reached.path
  have start := route.route.arm
  rw [ite_eq_left ok] at start
  have held : SigRetained q.mem j.mem := by
    rw [← start.2.2.2.2.2]
    exact ((SigLocals.frame base.frame (by decide) (by decide)).trans
      (.frame rem.frame (by decide) (by decide))).retained
  have orig := route.copy.originWith back.built back.record choice result.run verifier.path
    parser.path parser.fields.argument call (e := j) held
  refine ⟨reached.site route parser ok, orig, ?_,
    rem.active base (route.payload ok) start.2.2.2.2.1, parser.keyBytes, parser.sigBytes, ?_, ?_⟩
  · exact (orig.higher.read _ _ (by decide) (by decide) (by decide)).trans (check.noCache run)
  · rw [parser.keyBytes.1, parser.path.args.2.2.2.2.1, verifier.path.publicKey.2.2]
    exact seq.keySpace
  rw [parser.sigBytes.lastOffset.1, parser.path.args.2.2.2.2.2.2.2,
    verifier.path.signatureWords.2.2]
  exact seq.signaturePrefix

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
