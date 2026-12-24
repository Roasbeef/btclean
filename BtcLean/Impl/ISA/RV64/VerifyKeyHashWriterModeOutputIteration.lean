import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankStep

/-!
  # An effective RV64 output at any active position

  Every effective position names an existing original row.
  Only the blank path can avoid loading that row.

  Checked claims:
  * Each decision preserves the actual service responses.
  * A concrete reply sequence reaches every continuation.
  * The selected path writes the exact next independent prefix.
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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script : List UInt8}
  {signed : Script} {base : Word}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin}
variable {P Q : State → Prop} {n : Nat}

/-- A substituted output writes the local blank. Otherwise the
linked call writes this exact original row. -/
def OutputIteration (body : TxBody) (i j : Nat) (method : UInt8) (bytes : List UInt8)
    (s : State) (next : State → Prop) : Prop :=
  ∃ pos : j < body.outputs.val.length,
    if isSingle method.toUInt32 ∧ j < i then BlankStep bytes s next
    else OutputStep bytes body.outputs.val[j] s next

/-- Both row paths continue after the original checked returns. -/
theorem OutputIteration.extend (h : OutputIteration body i j method bytes s P)
    (step : ∀ {out}, P out → Q out) : OutputIteration body i j method bytes s Q := by
  obtain ⟨pos, path⟩ := h
  refine ⟨pos, ?_⟩
  split at path <;> rename_i branch
  · rw [ite_eq_left branch]
    exact path.extend step
  rw [ite_eq_right branch]
  exact path.extend step

/-- Either row path has an actual sequence of admitted responses. -/
theorem OutputIteration.witness (h : OutputIteration body i j method bytes s P) :
    ∃ out, P out := by
  obtain ⟨_, path⟩ := h
  split at path
  · exact path.witness
  exact path.witness

/-- An effective position executes the selected caller and writer
and reaches the next cursor with the exact independent prefix. -/
theorem AtOutput.step
    (h : AtOutput entry tx.body i j method (outputs tx.body i j method signed) s)
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (size : script.length ≤ 10000)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (limits : TxLimits tx.body)
    (small : signed.code.val.length ≤ 10000) (selected : tx.body.inputs.val[i]? = some input)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (active : j < outputCount tx.body i method.toUInt32) :
    OutputIteration tx.body i j method (outputs tx.body i j method signed) s
      (AtOutput entry tx.body i (j + 1) method
        (outputs tx.body i (j + 1) method signed)) := by
  refine ⟨active.trans_le (Core.Legacy.outputCount_valid regular), ?_⟩
  split
  · exact h.substitute image size guard limits small selected regular active (by assumption)
  exact h.original image size guard limits small selected regular active (by assumption)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
