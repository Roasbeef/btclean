import BtcLean.Impl.ISA.X86.EngineWitnessFlagParserResult
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierChoice
import BtcLean.Impl.ISA.Spend.VerifierScript

/-!
  # The x86-64 caller selects the verifier record for the flagged engine

  A failed parse retains the mapped error for the clearing path.
  Success reads the script pair from the actual receiver, selects
  index one and checks that the shortened signature fits its capacity.

  Checked claims:
  * The two parser services preserve the active script and separator.
  * The returned tag controls the checked record branch.
  * Neither selection changes the protected engine or caller memory.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate)
open RV64.NewEngine (SliceAt)
open RV64.Execute (Locked)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w : State} {flags : Script.Flags} {sig hash : List UInt8}

/-- The script index and fixed reads at the parser's actual return
come from the charged CHECKSIG call on this same constructor. -/
theorem ParserResult.fixed (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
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

/-- A non-nil tag reaches the preparation of the error record. A nil
tag selects the whole locking program and the original signature prefix. -/
theorem ParserResult.choose (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (unlock : PushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ y, VerifierSelected p w y ∧ VerifierScript y.mem ∧ ConstructorView m y.mem flags i ∧
      Core.Heap.Preserved live old 296 m y.mem := by
  obtain ⟨held, active⟩ := result.fixed parser verifier check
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
    exact unlock.signaturePrefix
  obtain ⟨y, selected⟩ := result.run.chooseWith parser.path parser.engine (parser.code 4 rfl)
    fits seen.headers seen.active seen.locking seen.reset
  refine ⟨y, selected, ?_⟩
  rw [selected.mem]
  exact ⟨seen, result.fields, result.kept⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
