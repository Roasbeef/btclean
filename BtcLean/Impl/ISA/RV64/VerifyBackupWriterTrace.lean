import BtcLean.Impl.ISA.RV64.VerifyBackupWriterReturn

/-!
  # Concrete executions of the RV64 legacy writer

  Checked claims:
  * Every admitted write and finalization can be reached by its calling trace.
  * CompactSize witnesses retain both writes whenever the count needs a payload.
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

/-- One checked interval of the legacy writer. Service steps require the
measured entry, its exact argument contract and the corresponding reply. -/
inductive WriterStep : State → State → Prop where
  /-- Every ordinary block follows checked RV64 instructions. -/
  | block {s t : State} (run : CheckedTrace permissions s t) : WriterStep s t
  /-- The writer appends the requested chunk to the current byte prefix. -/
  | write {s t : State} {bytes chunk : List UInt8} {ret : Word}
      (request : KeyHash.LegacyWriter.Request bytes chunk ret s)
      (reply : KeyHash.LegacyWriter.Reply s t) : WriterStep s t
  /-- Finalization produces the digest of the measured message. -/
  | finish {s t : State} {bytes : List UInt8} {ret : Word}
      (request : FinalRequest bytes ret s) (reply : FinalReply s t) : WriterStep s t
  /-- The checked call and its reply clear the result before finalization. -/
  | clear {s t : State} (run : ClearPath s t) : WriterStep s t

/-- Each writer trace is a finite, nonempty chain of checked intervals.
The endpoints at every join include the full register file and memory. -/
def WriterTrace : State → State → Prop := Relation.TransGen WriterStep

/-- Every ordinary block follows checked RV64 instructions. -/
theorem WriterTrace.block {s t : State} (run : CheckedTrace permissions s t) : WriterTrace s t :=
  .single (.block run)

/-- The writer appends the requested chunk to the current byte prefix. -/
theorem WriterTrace.write {s t : State} {bytes chunk : List UInt8} {ret : Word}
    (request : KeyHash.LegacyWriter.Request bytes chunk ret s)
    (reply : KeyHash.LegacyWriter.Reply s t) : WriterTrace s t :=
  .single (.write request reply)

/-- Finalization produces the digest of the measured message. -/
theorem WriterTrace.finish {s t : State} {bytes : List UInt8} {ret : Word}
    (request : FinalRequest bytes ret s) (reply : FinalReply s t) : WriterTrace s t :=
  .single (.finish request reply)

/-- The checked call and its reply clear the result before finalization. -/
theorem WriterTrace.clear {s t : State} (run : ClearPath s t) : WriterTrace s t :=
  .single (.clear run)

/-- Consecutive fragments share their complete intermediate state. -/
theorem WriterTrace.trans {s t u : State} (first : WriterTrace s t)
    (last : WriterTrace t u) : WriterTrace s u :=
  Relation.TransGen.trans first last

/-- A write reaches a concrete response satisfying the same continuation. -/
theorem writeTrace (h : WriteThrough bytes code ret s P) :
    ∃ t, WriterTrace s t ∧ P t := by
  obtain ⟨_, t, path, request, reply, after⟩ := h.witness
  exact ⟨t, .trans (.block path) (.write request reply), after⟩

/-- A finalize request has a concrete successor on the same writer path. -/
theorem finalTrace (h : FinalThrough bytes ret s P) :
    ∃ t, WriterTrace s t ∧ P t := by
  obtain ⟨call, path, request, next⟩ := h
  obtain ⟨t, reply⟩ := finalReply_exists call
  exact ⟨t, .trans (.block path) (.finish request reply), next t reply⟩

/-- Both the short and extended CompactSize paths reach their original
return site through every required writer call. -/
theorem compactTrace (h : CompactThrough bytes n ret s P nested) :
    ∃ t, WriterTrace s t ∧ P t := by
  obtain ⟨_, first, beginAt, arg, next⟩ := h
  obtain ⟨u, ok⟩ := reply_exists first
  have path₁ : WriterTrace s u := .trans (.block beginAt) (.write arg ok)
  specialize next u ok
  split at next
  · obtain ⟨out, run, _, post⟩ := next
    exact ⟨out, path₁.trans (.block run), post⟩
  obtain ⟨second, path, request, after⟩ := next
  obtain ⟨v, reply⟩ := reply_exists second
  obtain ⟨out, run, _, post⟩ := after v reply
  exact ⟨out, ((path₁.trans (.block path)).trans (.write request reply)).trans (.block run), post⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
