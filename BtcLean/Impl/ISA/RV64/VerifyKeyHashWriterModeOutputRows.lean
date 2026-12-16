import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputIteration

/-!
  # An interval of RV64 effective outputs

  The number of remaining outputs bounds the recursion. NONE
  and empty all-output vectors already sit at the exit.

  Checked claims:
  * Every interval carries the same caller and the advanced stream.
  * Every continuation has an actual joint execution.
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
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : hash.length = 20}
variable {P Q : State → Prop} {n : Nat}

/-- Every effective row follows the preceding checked update. -/
def OutputRows (body : TxBody) (i : Nat) (method : UInt8) (hash signature : List UInt8)
    (size : hash.length = 20) (j n : Nat) (s : State) (next : State → Prop) : Prop :=
  match n with
  | 0 => next s
  | k + 1 =>
    OutputIteration body i j method (outputs body i j method hash signature size) s fun t =>
      OutputRows body i method hash signature size (j + 1) k t next

/-- Extending an interval keeps every earlier output and admitted reply. -/
theorem OutputRows.extend (h : OutputRows body i method hash signature size j n s P)
    (step : ∀ {out}, P out → Q out) : OutputRows body i method hash signature size j n s Q := by
  induction n generalizing j s with
  | zero =>
    rw [OutputRows] at h ⊢
    exact step h
  | succ n ih =>
    rw [OutputRows] at h ⊢
    exact OutputIteration.extend h fun rest => ih rest

/-- Each checked interval admits a concrete return sequence. -/
theorem OutputRows.witness (h : OutputRows body i method hash signature size j n s P) :
    ∃ out, P out := by
  induction n generalizing j s with
  | zero =>
    rw [OutputRows] at h
    exact ⟨s, h⟩
  | succ n ih =>
    rw [OutputRows] at h
    obtain ⟨_, rest⟩ := OutputIteration.witness h
    exact ih rest

/-- The checked loop writes the exact effective records for any
bounded interval, including the empty interval at the final count. -/
theorem AtOutput.walk
    (h : AtOutput entry tx.body i j method (outputs tx.body i j method hash signature size) s)
    (image : ImageAt (supplied := caller tx i coin) hash entry.mem)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (limits : TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (fit : j + n ≤ outputCount tx.body i method.toUInt32) :
    OutputRows tx.body i method hash signature size j n s
      (AtOutput entry tx.body i (j + n) method
        (outputs tx.body i (j + n) method hash signature size)) := by
  induction n generalizing j s with
  | zero =>
    rw [OutputRows]
    exact h
  | succ n ih =>
    rw [OutputRows]
    apply (h.step image guard limits selected regular (by omega)).extend
    intro t next
    rw [show j + (n + 1) = (j + 1) + n by omega]
    exact ih next (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
