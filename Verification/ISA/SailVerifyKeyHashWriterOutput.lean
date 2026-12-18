import SailVerifyKeyHashWriterCompact
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputsReach

/-!
  # Pairing the original output and locking script

  Checked claims:
  * After the value and length writes, only a nonempty
    script takes the third write. Both branches return on
    the original checked path.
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
variable {code : List UInt8} {x : TxOut}

/-- The measured length determines whether the checked path
writes script bytes before returning to the output loop. -/
theorem locking (run : LockingThrough entry bytes code s P)
    (step : ∀ t, Path s t → P t → Q t) :
    LockingThrough entry bytes code s Q := by
  unfold LockingThrough at run ⊢
  split at run <;> rename_i empty
  · rw [ite_eq_left empty]
    obtain ⟨out, path, post, more⟩ := run
    exact ⟨out, path, post, step out (segment path) more⟩
  rw [ite_eq_right empty]
  apply write run
  rintro back sent ⟨out, path, post, more⟩
  exact ⟨out, path, post, step out (sent.trans (segment path)) more⟩

/-- Every original output contributes its value, counted script
and both actual client transfers to the same reached state. -/
theorem original (run : OutputStep bytes x s P)
    (step : ∀ t, Path s t → P t → Q t) :
    OutputStep bytes x s Q := by
  obtain ⟨call, first, value⟩ := run
  refine ⟨call, first, ?_⟩
  apply write value
  rintro back sent ⟨start, second, count⟩
  refine ⟨start, second, ?_⟩
  apply compact count
  intro counted sized script
  apply locking script
  rintro last bodyPath ⟨out, exit, more⟩
  have amount := ((segment first).trans sent).trans (segment second)
  exact ⟨out, exit, step out (((amount.trans sized).trans bodyPath).trans (segment exit)) more⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.locking
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.original

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
