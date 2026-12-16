import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeClear

/-!
  # The two possible RV64 writes for a nonselected input

  The skipped script contributes a zero count. Its sequence uses
  either the ordinary copy or the four-byte zero argument.

  Checked claims:
  * Every path has an outpoint, the empty count and the proper sequence site.
  * Every such continuation admits a concrete execution.
  * The same byte fields extend the independent effective input prefix.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)

variable {P Q : State → Prop} {input : TxIn}

/-- The nonselected path performs its two outpoint writes, a count
of zero, and the sequence action chosen by the observed mode. -/
def OtherThrough (bytes : List UInt8) (x : TxIn) (method : UInt8) (s : State)
    (next : State → Prop) : Prop :=
  let first := pointBytes bytes x
  let counted := first ++ CompactSize.encode 0
  PairThrough bytes x method s fun atTest =>
    SkipThrough first atTest fun atCopy =>
      if clears method then ClearThrough counted atCopy next
      else SequenceThrough counted x atCopy next

/-- Extending the sequence continuation follows the same branch. -/
theorem OtherThrough.extend (h : OtherThrough bytes input method s P)
    (step : ∀ {out}, P out → Q out) : OtherThrough bytes input method s Q := by
  apply PairThrough.extend h
  intro mid skip
  apply skip.extend
  intro after run
  split at run
  · rename_i clear
    rw [ite_eq_left clear]
    exact run.extend step
  rename_i keep
  rw [ite_eq_right keep]
  exact run.extend step

/-- Each mode has a concrete return through its own sequence site. -/
theorem OtherThrough.witness (h : OtherThrough bytes input method s P) :
    ∃ out, P out := by
  obtain ⟨_, skip⟩ := PairThrough.witness h
  obtain ⟨_, run⟩ := SkipThrough.witness skip
  split at run <;> exact run.witness

/-- Every nonselected input retains its original outpoint, emits
an empty script and changes only the mode-specific sequence bytes. -/
theorem otherBytes (valid : i < body.inputs.val.length)
    (size : hash.length = 20) (active : j < body.inputs.val.length)
    (full : ¬anyoneCanPay method.toUInt32) (other : j ≠ i) :
    let x := body.inputs.val[j]
    records body i (j + 1) method hash signature size =
      pointBytes (records body i j method hash signature size) x ++ CompactSize.encode 0 ++
        Codec.encode (if clears method then 0 else x.sequence) := by
  intro x
  have active' : j < inputCount body method.toUInt32 := by rwa [inputCount, ite_eq_right full]
  rw [records, Core.Legacy.record_step valid _ active']
  simp only [inputSource, Core.Legacy.inputSequence, selectedInput, ite_eq_right full,
    beq_eq_false_iff_ne.mpr other, Bool.false_eq_true, Bool.not_false, Bool.true_and,
    ↓reduceIte, List.append_nil]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
