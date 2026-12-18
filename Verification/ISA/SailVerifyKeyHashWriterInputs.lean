import SailVerifyKeyHashWriterOther

/-!
  # Pairing the effective input loop

  Checked claims:
  * The original source choice, selected index, count and
    every allowed writer reply are kept through the loop.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool}

/-- Each live row follows its own source slot under the original
input mask and its own continuation after the checked writes. -/
theorem inputRow (run : Iteration body i j method bytes hash s P)
    (step : ∀ t, Path s t → P t → Q t) :
    Iteration body i j method bytes hash s Q := by
  obtain ⟨active, x, source, branch⟩ := run
  refine ⟨active, x, source, ?_⟩
  split at branch <;> rename_i choose
  · rw [ite_eq_left choose]
    exact chosen branch step
  rw [ite_eq_right choose]
  exact other branch step

/-- The entire ordered effective input vector, possibly already
exhausted, supplies a path from the original cursor on every reply. -/
theorem inputs (run : Rows body i method hash signature size j n s P)
    (step : ∀ t, Path s t → P t → Q t) :
    Rows body i method hash signature size j n s Q := by
  induction n generalizing j s with
  | zero =>
    rw [Rows] at run ⊢
    exact step s .refl run
  | succ n ih =>
    rw [Rows] at run ⊢
    apply inputRow run
    intro t row rest
    exact ih rest fun out tail => step out (row.trans tail)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.inputRow
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.inputs

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
