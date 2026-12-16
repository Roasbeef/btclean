import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOtherRow

/-!
  # RV64 input intervals on either side of the selected record

  The selected position splits the input vector into two intervals.
  Recursion on their lengths handles empty intervals and does not
  require any bound on the number of service replies.

  Checked claims:
  * Every permitted sequence of replies advances the same cursor.
  * Every finite interval has a joint execution.
  * The count and selected index constrain every step.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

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
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}


variable {P Q : State → Prop} {n : Nat} {size : hash.length = 20}

/-- Each step on an unselected interval uses the actual array
element, the current prefix and the previous machine state. -/
def RowsThrough (body : TxBody) (i : Nat) (hash signature : List UInt8)
    (size : hash.length = 20) (j n : Nat) (s : State) (next : State → Prop) : Prop :=
  match n with
  | 0 => next s
  | k + 1 =>
    ∃ active : j < body.inputs.val.length, j ≠ i ∧
      OtherThrough (inputBytes body i j hash signature size) body.inputs.val[j] s fun t =>
        RowsThrough body i hash signature size (j + 1) k t next

/-- A postcondition from the end of an interval can be continued
without choosing new intermediate states or SHA responses. -/
theorem RowsThrough.extend (h : RowsThrough body i hash signature size j n s P)
    (step : ∀ {out}, P out → Q out) : RowsThrough body i hash signature size j n s Q := by
  induction n generalizing j s with
  | zero =>
    rw [RowsThrough] at h ⊢
    exact step h
  | succ n ih =>
    rw [RowsThrough] at h ⊢
    obtain ⟨active, other, walk⟩ := h
    exact ⟨active, other, walk.extend fun rest => ih rest⟩

/-- Picking one admitted reply at every call gives a concrete end
state for every interval, including the empty one. -/
theorem RowsThrough.witness (h : RowsThrough body i hash signature size j n s P) :
    ∃ out, P out := by
  induction n generalizing j s with
  | zero =>
    rw [RowsThrough] at h
    exact ⟨s, h⟩
  | succ n ih =>
    rw [RowsThrough] at h
    obtain ⟨_, _, walk⟩ := h
    obtain ⟨_, rest⟩ := walk.witness
    exact ih rest

/-- Any interval inside the vector that omits the selected index
executes all its inputs and reaches its precise final prefix. -/
theorem AtRow.walk (h : AtRow entry tx.body i j
    (inputBytes tx.body i j hash signature size) s)
    (image : ImageAt (supplied := caller tx i coin) hash entry.mem)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (fit : j + n ≤ tx.body.inputs.val.length)
    (awayFrom : ∀ k, j ≤ k → k < j + n → k ≠ i) :
    RowsThrough tx.body i hash signature size j n s
      (AtRow entry tx.body i (j + n) (inputBytes tx.body i (j + n) hash signature size)) := by
  induction n generalizing j s with
  | zero =>
    rw [RowsThrough]
    exact h
  | succ n ih =>
    have active : j < tx.body.inputs.val.length := by omega
    have other := awayFrom j le_rfl (by omega)
    rw [RowsThrough]
    refine ⟨active, other, (h.other size image guard limits selected active other).extend ?_⟩
    intro t next
    rw [show j + (n + 1) = (j + 1) + n by omega]
    exact ih next (by omega) (fun k lo hi => awayFrom k (by omega) (by omega))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
