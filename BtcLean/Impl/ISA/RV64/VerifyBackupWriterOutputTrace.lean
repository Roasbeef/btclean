import BtcLean.Impl.ISA.RV64.VerifyBackupWriterInputTrace

/-!
  # RV64 output serialization as one finite execution

  Checked claims:
  * Ordinary outputs use the actual locking bytes and SINGLE blanks have no payload.
  * The output loop continues from the reached input test to the lock time.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open KeyHash (deleteFrame)
open Core.Legacy (image)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

open KeyHash (AtSignatureHash ImageAt)
open Core.Legacy (caller)
variable {empty : Bool} {r rs : Nat → Word}

open BtcLean.Impl.ISA.EvalImages
open Core.Legacy (inputCount outputCount)
open BtcLean.Script.Sighash (isSingle)
open BtcLean.Serialize
open KeyHash.LegacyWriter
open KeyHash.LegacyWriter.Modes
variable {entry x y p : State} {size : hash.length = 20} {P Q : State → Prop}

variable {bytes code : List UInt8} {ret : Word} {n j : Nat} {nested : Bool}
  {body : TxBody} {output : TxOut}

/-- An ordinary output writes the amount and the count and performs
a payload write exactly when its script is nonempty. -/
theorem outputTrace (h : OutputStep bytes output s P) :
    ∃ t, WriterTrace s t ∧ P t := by
  obtain ⟨_, start, fields⟩ := h
  obtain ⟨_, amount, _, path, count⟩ := writeTrace fields
  obtain ⟨_, counted, payloads⟩ := compactTrace count
  have beginAt := (WriterTrace.block start).trans amount
  have before := (beginAt.trans (.block path)).trans counted
  unfold LockingThrough at payloads
  split at payloads
  · obtain ⟨_, finish, _, t, branch, post⟩ := payloads
    exact ⟨t, before.trans (.block (finish.trans branch)), post⟩
  obtain ⟨_, wrote, _, finish, _, t, branch, post⟩ := writeTrace payloads
  exact ⟨t, (before.trans wrote).trans (.block (finish.trans branch)), post⟩

/-- Each blank SINGLE output still reaches the real amount and count writes. -/
theorem blankTrace (h : BlankStep bytes s P) :
    ∃ t, WriterTrace s t ∧ P t := by
  obtain ⟨_, start, fields⟩ := h
  obtain ⟨_, amount, _, path, count⟩ := writeTrace fields
  obtain ⟨_, counted, _, finish, _, t, branch, post⟩ := compactTrace count
  have beginAt := (WriterTrace.block start).trans amount
  have before := (beginAt.trans (.block path)).trans counted
  exact ⟨t, before.trans (.block (finish.trans branch)), post⟩

/-- Every effective output row starts at the actual state left by
the preceding output. A zero count leaves that state unchanged. -/
theorem outputRowsTrace (h : Modes.OutputRows body i method hash left size j n s P) :
    ∃ t, WriterTrace s t ∧ P t := by
  induction n generalizing j s with
  | zero =>
    rw [Modes.OutputRows] at h
    exact ⟨s, .block .refl, h⟩
  | succ n ih =>
    rw [Modes.OutputRows] at h
    obtain ⟨_, row⟩ := h
    split at row
    · obtain ⟨_, path, tail⟩ := blankTrace row
      obtain ⟨t, rest, post⟩ := ih tail
      exact ⟨t, path.trans rest, post⟩
    obtain ⟨_, path, tail⟩ := outputTrace row
    obtain ⟨t, rest, post⟩ := ih tail
    exact ⟨t, path.trans rest, post⟩

/-- The same transaction writer that emitted the selected inputs
also reaches the output count, every output and the lock-time load. -/
theorem WriterOutputs.trace (h : WriterOutputs tx i hash left method size entry P) :
    ∃ t, WriterTrace entry t ∧ P t := by
  obtain ⟨_, start, _, run, _, count⟩ := WriterInputs.trace h
  obtain ⟨_, counted, _, _, enter, rows⟩ := compactTrace count
  obtain ⟨t, tail, _, _, post⟩ := outputRowsTrace rows
  have head := (start.trans (.block run)).trans counted
  exact ⟨t, (head.trans (.block enter)).trans tail, post⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
