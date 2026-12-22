import BtcLean.Impl.ISA.RV64.VerifyBackupWriterTrace

/-!
  # RV64 input serialization as one finite execution

  Checked claims:
  * Both input branches retain each write request and its actual response.
  * The input loop starts from the measured transaction and reaches the output test.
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

/-- A measured write followed by ordinary instructions retains
both the call and the path from the same response. -/
private theorem throughBlock
    (h : WriteThrough bytes code ret s fun back =>
      ∃ out, CheckedTrace permissions back out ∧ P out) :
    ∃ t, WriterTrace s t ∧ P t := by
  obtain ⟨_, path, t, run, post⟩ := writeTrace h
  exact ⟨t, path.trans (.block run), post⟩

/-- A serialized outpoint contains the two successive writes of
its transaction identifier and output index. -/
theorem pointTrace (h : PairThrough bytes input method s P) :
    ∃ t, WriterTrace s t ∧ P t := by
  obtain ⟨_, start, index⟩ := writeTrace h
  obtain ⟨t, finish, post⟩ := writeTrace index
  exact ⟨t, start.trans finish, post⟩

/-- The selected input writes its outpoint, counted script and sequence. -/
theorem chosenTrace (h : ChosenThrough bytes code input method s P) :
    ∃ t, WriterTrace s t ∧ P t := by
  obtain ⟨_, start, script⟩ := pointTrace h
  obtain ⟨_, scan, count⟩ := script
  obtain ⟨_, counted, _, step, data⟩ := compactTrace count
  obtain ⟨_, wrote, sequence⟩ := throughBlock data
  obtain ⟨t, finish, post⟩ := throughBlock sequence
  exact ⟨t, ((((start.trans (.block scan)).trans counted).trans (.block step)).trans wrote).trans
    finish, post⟩

/-- An unselected input writes a zero script count and the sequence
selected by the method. -/
theorem otherTrace (h : Modes.OtherThrough bytes input method s P) :
    ∃ t, WriterTrace s t ∧ P t := by
  obtain ⟨_, start, _, scan, count⟩ := pointTrace h
  obtain ⟨_, counted, _, step, data⟩ := compactTrace count
  have before := ((start.trans (.block scan)).trans counted).trans (.block step)
  split at data <;> obtain ⟨t, finish, post⟩ := throughBlock data <;>
    exact ⟨t, before.trans finish, post⟩

/-- There is a contiguous writer trace for the entire input range,
including the empty interval. -/
theorem rowsTrace (h : Modes.Rows body i method hash left size j n s P) :
    ∃ t, WriterTrace s t ∧ P t := by
  induction n generalizing j s with
  | zero =>
    rw [Modes.Rows] at h
    exact ⟨s, .block .refl, h⟩
  | succ n ih =>
    rw [Modes.Rows] at h
    obtain ⟨_, _, _, row⟩ := h
    split at row
    · obtain ⟨_, path, tail⟩ := chosenTrace row
      obtain ⟨t, rest, post⟩ := ih tail
      exact ⟨t, path.trans rest, post⟩
    obtain ⟨_, path, tail⟩ := otherTrace row
    obtain ⟨t, rest, post⟩ := ih tail
    exact ⟨t, path.trans rest, post⟩

/-- The version, count and every input share a checked path from
the exact SignatureHash entry to its output test. -/
theorem WriterInputs.trace (h : WriterInputs tx i hash left method size entry P) :
    ∃ t, WriterTrace entry t ∧ P t := by
  obtain ⟨_, _, choice, version, req, _, ⟨s, reply⟩, resume⟩ := h
  obtain ⟨_, _, toCtor, _, ctor, _, issue⟩ := version.path
  have start := ((choice.path.trans toCtor).trans ctor).trans issue
  obtain ⟨_, _, site, count⟩ := resume s reply
  obtain ⟨_, counted, _, _, done, _, enter, _, rows⟩ := compactTrace count
  obtain ⟨t, endAt, _, _, post⟩ := rowsTrace rows
  have first : WriterTrace entry s := .trans (.block start) (.write req reply)
  have head := (first.trans (.block site.path)).trans counted
  exact ⟨t, (head.trans (.block (done.trans enter))).trans endAt, post⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
