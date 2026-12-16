import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputStep

/-!
  # All original outputs in the RV64 signing loop

  A cursor gives the next row and the number of rows left. The
  recursion is over that number, so each write starts from the state
  reached by the previous comparison and the zero case makes no call.

  Checked claims:
  * Each interval through the last output has a joint execution.
  * Every permitted choice of replies gives the same signing prefix.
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

open BtcLean.Serialize
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}

variable {P Q : State → Prop} {n : Nat} {size : hash.length = 20}


/-- An interval starts at the current cursor. Every row writes
the next original output with the previously established prefix. -/
def OutputRows (body : TxBody) (i : Nat) (hash signature : List UInt8)
    (size : hash.length = 20) (j n : Nat) (s : State) (next : State → Prop) : Prop :=
  match n with
  | 0 => next s
  | k + 1 =>
    ∃ active : j < body.outputs.val.length,
      OutputStep (outputBytes body i j hash signature size) body.outputs.val[j] s fun t =>
        OutputRows body i hash signature size (j + 1) k t next

/-- Extending an output interval preserves every intermediate
caller, receiver and response. -/
theorem OutputRows.extend (h : OutputRows body i hash signature size j n s P)
    (step : ∀ {out}, P out → Q out) : OutputRows body i hash signature size j n s Q := by
  induction n generalizing j s with
  | zero =>
    rw [OutputRows] at h ⊢
    exact step h
  | succ n ih =>
    rw [OutputRows] at h ⊢
    obtain ⟨active, walk⟩ := h
    exact ⟨active, walk.extend fun rest => ih rest⟩

/-- A concrete sequence of permitted replies reaches the end
of any checked interval, including an empty one. -/
theorem OutputRows.witness (h : OutputRows body i hash signature size j n s P) :
    ∃ out, P out := by
  induction n generalizing j s with
  | zero =>
    rw [OutputRows] at h
    exact ⟨s, h⟩
  | succ n ih =>
    rw [OutputRows] at h
    obtain ⟨_, walk⟩ := h
    obtain ⟨_, rest⟩ := walk.witness
    exact ih rest

/-- The linked loop writes each original output in the chosen
interval and retains the exact prefix and next position. -/
theorem AtOutput.walk
    (h : AtOutput entry tx.body j (outputBytes tx.body i j hash signature size) s)
    (image : ImageAt (supplied := caller tx i coin) hash entry.mem)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (limits : TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (fit : j + n ≤ tx.body.outputs.val.length) :
    OutputRows tx.body i hash signature size j n s
      (AtOutput entry tx.body (j + n) (outputBytes tx.body i (j + n) hash signature size)) := by
  induction n generalizing j s with
  | zero =>
    rw [OutputRows]
    exact h
  | succ n ih =>
    have active : j < tx.body.outputs.val.length := by omega
    rw [OutputRows]
    refine ⟨active, (h.step image guard limits selected active).extend ?_⟩
    intro t next
    rw [show j + (n + 1) = (j + 1) + n by omega]
    exact ih next (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
