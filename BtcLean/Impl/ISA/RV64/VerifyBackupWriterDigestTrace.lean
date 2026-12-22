import BtcLean.Impl.ISA.RV64.VerifyBackupWriterOutputTrace

/-!
  # Returning the exact RV64 writer state to the signature checker

  Checked claims:
  * The two SHA rounds use consecutive responses on the same path.
  * The returned state is reached from the selected SignatureHash call.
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

/-- Both finalization replies, the intervening write and the checked
return instruction lead to a concrete successor of the calling writer. -/
theorem digestTrace (h : KeyHash.LegacyWriter.DigestThrough entry bytes s P) :
    ∃ last x, WriterTrace s last ∧ Returns permissions last (· = x) ∧
      MessagePost entry x (Script.Sighash.digest bytes) ∧ P x := by
  obtain ⟨_, clear, first⟩ := h
  obtain ⟨_, hash, next⟩ := finalTrace first
  obtain ⟨_, write, second⟩ := writeTrace next
  obtain ⟨last, finish, before, x, path, ret, step, after⟩ := finalTrace second
  have beginAt := (WriterTrace.clear clear).trans hash
  exact ⟨last, x, (beginAt.trans write).trans finish,
    ⟨before, x, path, ret, step, rfl⟩, after⟩

/-- A single path runs the original transaction writer and both SHA
rounds, then returns the independently specified legacy digest to the
checker. Its continuation starts at that exact returned state. -/
theorem WriterReturn.trace (h : WriterReturn tx i hash left method size entry P) :
    ∃ last x, WriterTrace entry last ∧ Returns permissions last (· = x) ∧
      MessagePost entry x
        (Script.Sighash.legacy (Spend.keyHashCode hash left) tx i method.toUInt32) ∧ P x := by
  obtain ⟨_, outputs, lock⟩ := WriterOutputs.trace h
  obtain ⟨_, lockTime, methodWrite⟩ := writeTrace lock
  obtain ⟨_, tag, _, _, run⟩ := writeTrace methodWrite
  obtain ⟨last, x, rounds, ret, _, actual⟩ := digestTrace run
  exact ⟨last, x, ((outputs.trans lockTime).trans tag).trans rounds, ret, actual⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
