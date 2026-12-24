import BtcLean.Impl.ISA.X86.EngineWitnessFlagChoice
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyFrame
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyParseExit

/-!
  # The x86-64 verifier branch from the live parser frame

  The error branch after an empty key shares the parser epilogue and
  verifier choice with nonempty keys. No key descriptor is read again.

  Checked claims:
  * The parser returns the method and error through its original link.
  * The verifier receives the selected script and preserves its caller.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate)
open RV64.NewEngine (SliceAt)
open RV64.Execute (Locked)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method op : UInt8}
  {m left right : Memory} {s z a t p u w y b d q r : State} {flags : Script.Flags}
  {sig pk hash : List UInt8}

/-- The live parser frame and the reached answer determine the method,
error interface and restored engine state without another key read. -/
theorem AnswerState.returnsWithFrame (exit : AnswerState m flags i signature key method t u)
    (parser : ParserReturnFrame m flags i signature s t)
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    ∃ w, ParserResult m flags i signature key method t u w := by
  obtain ⟨w, run⟩ := exit.exit.returnsWith parser.kept (parser.code 3 rfl)
    (parserData ok)
  have heap : w.mem = u.mem := run.regs.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, value, tag, ptr⟩ := run.regs
  refine ⟨w, run, run.accepted, value, ?_, run.rejected, ?_, ?_⟩
  · intro err
    have failed : ¬(keyParses key.data && signatureParses signature.data.dropLast) = true := by
      rw [Bool.and_eq_true]
      exact fun ok => err (run.accepted.mpr ok)
    rw [ite_eq_right failed] at tag ptr
    exact ⟨tag, ptr⟩
  · rw [heap]
    exact exit.fields
  rw [heap]
  exact exit.kept

/-- The live parser frame follows the same charged CHECKSIG call and
preserves its engine reads and script index. -/
theorem ParserResult.fixedWithFrame (result : ParserResult m flags i signature key method p u w)
    (parser : ParserReturnFrame m flags i signature t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a) :
    Locked (window 0) (window 1) s.mem w.mem ∧ readLE w.mem (window 0 + 152) 8 = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨_, _, _, _, jump, _, entry⟩ := call.1
  obtain ⟨_, pop, path⟩ := verifier.path
  have frame := result.run.start.1.frame
  rw [result.run.regs.2.2.2.2.2.2.2.1]
  constructor
  · apply Locked.after (show Locked (window 0) (window 1) s.mem a.mem from
      ⟨check.fixed, check.reset⟩)
    intro addr n read
    have fixed : FixedRead addr n := read
    refine (frame _ _ (fixed.apart ?_ ?_)).trans
      ((parser.path.2.2 _ _ (fixed.apart ?_ ?_)).trans
        ((baseFrame path _ _ (fixed.apart ?_ ?_)).trans
          (pop.path.keep (fixed.apart ?_ ?_) fixed.dup.2.2.2.2.2.1)))
    all_goals exact separate (by decide) (by decide) (by decide)
  have stack : DisjointRead checkFrame 1400 (window 0 + 152) 8 :=
    separate (by decide) (by decide) (by decide)
  refine (frame _ _ ?_).trans ((parser.path.2.2 _ _ ?_).trans ((baseFrame path _ _ stack).trans
    ((pop.path.keep stack ?_).trans ((entry.engine 152 8 (by decide)).trans jump.context.1))))
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The parser tag selects the checked verifier record using only the
live frame and the original signature prefix capacity. -/
theorem ParserResult.chooseWithFrame (result : ParserResult m flags i signature key method p u w)
    (parser : ParserReturnFrame m flags i signature t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (room : (word signature.data.dropLast.length).toNat ≤
      (sliceCapacity 0 sig.length signature.opcode).toNat) (size : hash.length = 20) :
    ∃ y, VerifierSelected p w y ∧ VerifierScript y.mem ∧ ConstructorView m y.mem flags i ∧
      Core.Heap.Preserved live old 296 m y.mem := by
  obtain ⟨held, active⟩ := result.fixedWithFrame parser verifier check
  obtain ⟨_, _, _, _, success⟩ := built
  have script : SliceAt s.mem (window 1 + 24) 0x9000
      (word (Script.payToPubKeyHashScript hash).length)
      (word (Script.payToPubKeyHashScript hash).length) := (returnedFrame success).locking
  rw [keyHashLength size] at script
  have seen := VerifierScript.readback held success.headers.1 script active
  have fits : (p.regs 6 + -1).toNat ≤ (p.regs 8).toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, capacity⟩ := parser.path.2.1
    obtain ⟨_, _, _, _, _, cap⟩ := verifier.words
    rw [parser.sigBytes.prefix, capacity, cap]
    exact room
  obtain ⟨y, selected⟩ := result.run.chooseWith parser.path parser.engine (parser.code 4 rfl)
    fits seen.headers seen.active seen.locking seen.reset
  refine ⟨y, selected, ?_⟩
  rw [selected.mem]
  exact ⟨seen, result.fields, result.kept⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
