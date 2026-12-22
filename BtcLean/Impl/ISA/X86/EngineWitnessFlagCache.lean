import BtcLean.Impl.ISA.X86.EngineWitnessFlagSingle
import BtcLean.Impl.ISA.X86.EngineWitnessFlagView
import BtcLean.Impl.ISA.X86.EngineWitnessFlagTerminal
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchSite

/-!
  # The x86-64 nil cache on the verifier path

  The constructor's signature cache is nil. The intervening script
  execution, parser and verifier copies preserve that exact slot.

  Checked claims:
  * The selected constructor supplies the nil pointer at offset 88.
  * The measured verifier sees the same cache word after both calls.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside priorSpan)
open RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r j : State} {sig hash : List UInt8}

/-- The successful constructor writes the nil signature cache into
the same engine that reaches CHECKSIG. -/
theorem ReachedCheckSig.noCache
    (check : ReachedCheckSig m sig hash signature key s z left right a)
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

/-- The pop, parser, copied verifier and two actual wrapper frames
preserve the same outer caller and all untouched engine fields. -/
theorem RemovalReached.higher (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t) :
    EqualKept a.mem j.mem := by
  obtain ⟨_, step, invoke⟩ := reached.path
  obtain ⟨_, pops, base⟩ := verifier.path
  have first := SigLocals.frame (baseFrame base) (by decide) (by decide)
  have next := first.trans (.frame parser.path.2.2 (by decide) (by decide))
  have restored := next.trans (.frame (back.built.through back.record choice result.run)
    (by decide) (by decide))
  have moved := restored.trans (.frame route.copy.frame (by decide) (by decide))
  have saved := SigLocals.frame (invoke.frame step) (by decide) (by decide)
  have held := (moved.trans (.frame route.route.frame (by decide) (by decide))).trans saved
  exact fun x n span gap depth => (held _ _ span gap).trans (pops.path.keep
    (gap.storeField (checkFrame.toNat - 0x7000) 1400 (by decide)) depth)

/-- The caller's nil pointer survives through the actual removal call. -/
theorem RemovalReached.noCache (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (run : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s) :
    readLE j.mem (window 0 + 88) 8 = 0 := by
  have held := reached.higher route back choice result parser verifier
  exact (held _ _ (priorSpan (by decide)) (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans (check.noCache run)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
