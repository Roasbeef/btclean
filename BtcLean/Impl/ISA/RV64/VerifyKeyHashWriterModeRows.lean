import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeRow

/-!
  # Ordered RV64 input iterations

  The loop length counts remaining effective inputs, so each
  iteration passes its successor to a strictly shorter proof.

  Checked claims:
  * Continuation extension preserves every previous response.
  * Concrete choices from each iteration give an end state.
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

variable {P Q : State → Prop} {n : Nat} {size : hash.length = 20}

/-- A checked ordered interval of input writes under one method. -/
def Rows (body : TxBody) (i : Nat) (method : UInt8) (hash signature : List UInt8)
    (size : hash.length = 20) (j n : Nat) (s : State) (next : State → Prop) : Prop :=
  match n with
  | 0 => next s
  | k + 1 =>
    Iteration body i j method (records body i j method hash signature size)
      (Spend.keyHashCode hash signature) s fun t =>
        Rows body i method hash signature size (j + 1) k t next

/-- Each consequence follows the original interval and each admitted response. -/
theorem Rows.extend (h : Rows body i method hash signature size j n s P)
    (step : ∀ {out}, P out → Q out) : Rows body i method hash signature size j n s Q := by
  induction n generalizing j s with
  | zero =>
    rw [Rows] at h ⊢
    exact step h
  | succ n ih =>
    rw [Rows] at h ⊢
    exact Iteration.extend h fun rest => ih rest

/-- Each interval has a concrete execution through the final iteration. -/
theorem Rows.witness (h : Rows body i method hash signature size j n s P) :
    ∃ out, P out := by
  induction n generalizing j s with
  | zero =>
    rw [Rows] at h
    exact ⟨s, h⟩
  | succ n ih =>
    rw [Rows] at h
    obtain ⟨_, rest⟩ := Iteration.witness h
    exact ih rest

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
