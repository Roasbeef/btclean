import BtcLean.Impl.ISA.RV64.EngineWitnessFlagParserResult
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierChoice
import BtcLean.Impl.ISA.Spend.VerifierScript

/-!
  # The RV64 caller selects the verifier record for the flagged engine

  A failed parse retains the mapped error for the clearing path.
  Success reads the script pair from the actual receiver, selects
  index one and checks that the shortened signature fits its capacity.

  Checked claims:
  * The proof uses the saved signature and parser frame for either key length.
  * The two parser services preserve the active script and separator.
  * The returned tag controls the checked record branch.
  * Neither selection changes the protected engine or caller memory.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w : State} {flags : Script.Flags} {sig hash : List UInt8}

/-- The actual parser return retains the locking script index and the
original constructor fields through both parser prologues. -/
theorem ParserResult.fixedWithFrame (result : ParserResult m flags i signature key method p u w)
    (parser : SignatureParserFrame m flags i signature t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a) :
    Locked (window 0) (window 1) s.mem w.mem ∧ readLE w.mem (window 0 + 152) 8 = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  have frame := result.run.start.2.1
  rw [result.run.regs.2.2.2.1]
  constructor
  · apply Locked.after (show Locked (window 0) (window 1) s.mem a.mem from
      ⟨check.fixed, check.reset⟩)
    intro addr n read
    refine (frame _ _ (read.apart ?_ ?_)).trans ((parser.path.frame _ _ (read.apart ?_ ?_)).trans
      (verifier.path.read (read.apart ?_ ?_) read.away.2.2.1))
    all_goals exact separate (by decide) (by decide) (by decide)
  refine (frame _ _ ?_).trans ((parser.path.frame _ _ ?_).trans
    ((verifier.path.read ?_ ?_).trans call.2.1.2.2.fields.1))
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The script index and fixed reads at the parser's actual return
come from the charged CHECKSIG call on this same constructor. -/
theorem ParserResult.fixed (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a) :
    Locked (window 0) (window 1) s.mem w.mem ∧ readLE w.mem (window 0 + 152) 8 = 1 :=
  result.fixedWithFrame parser.signatureFrame verifier check

/-- With room for the selected signature prefix, the returned tag
selects the error record or signing branch on the original locking script. -/
theorem ParserResult.chooseWithFrame (result : ParserResult m flags i signature key method p u w)
    (parser : SignatureParserFrame m flags i signature t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (fitsPrefix : (word signature.data.dropLast.length).toNat ≤
      (sliceCapacity 0 sig.length signature.opcode).toNat)
    (size : hash.length = 20) :
    ∃ y, VerifierSelected p w y ∧ VerifierScript y.mem ∧ ConstructorView m y.mem flags i ∧
      Core.Heap.Preserved live old 296 m y.mem := by
  obtain ⟨held, active⟩ := result.fixedWithFrame parser verifier check
  obtain ⟨_, _, _, _, success⟩ := built
  have script : SliceAt s.mem (window 1 + 24) 0x9000
      (word (Script.payToPubKeyHashScript hash).length)
      (word (Script.payToPubKeyHashScript hash).length) := (returnedFrame success).locking
  rw [keyHashLength size] at script
  have seen := VerifierScript.readback held success.headers.1 script active
  have fits : (p.regs 14 + -1).toNat ≤ (p.regs 15).toNat := by
    obtain ⟨_, _, _, _, _, _, _, capacity⟩ := parser.path.args
    rw [parser.sigBytes.lastOffset.1, capacity, verifier.path.signatureWords.2.2]
    exact fitsPrefix
  obtain ⟨y, selected⟩ := result.run.chooseWith parser.path parser.engine (parser.code 6 rfl)
    fits seen.headers seen.active seen.locking seen.reset
  refine ⟨y, selected, ?_⟩
  rw [selected.mem]
  exact ⟨seen, result.fields, result.kept⟩

/-- A non-nil tag reaches the preparation of the error record. A nil
tag selects the whole locking program and the original signature prefix. -/
theorem ParserResult.choose (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (unlock : PushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ y, VerifierSelected p w y ∧ VerifierScript y.mem ∧ ConstructorView m y.mem flags i ∧
      Core.Heap.Preserved live old 296 m y.mem :=
  result.chooseWithFrame parser.signatureFrame verifier check built unlock.signaturePrefix size

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
