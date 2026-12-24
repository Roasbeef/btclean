import BtcLean.Impl.ISA.RV64.VerifyBackupWriterOutputs
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeDouble
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterResumed

/-!
  # The RV64 writer returns the selected signing digest

  The output cursor feeds lock time and the full hash type into the
  same signing stream. The two finalizations and the digest write
  follow the linked SHA service requests.

  Checked claims:
  * All ordinary methods return the selected digest with a framed caller.
  * At least one sequence of admitted responses reaches the continuation.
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
  {script : List UInt8}
  {signed : Script} {base : Word} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open KeyHash (deleteFrame)
open Core.Legacy (image)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

open KeyHash (AtSignatureHash ScriptImage)
open Core.Legacy (caller)
variable {empty : Bool} {r rs : Nat → Word}

open BtcLean.Impl.ISA.EvalImages
open Core.Legacy (inputCount outputCount)
open BtcLean.Script.Sighash (isSingle)
open BtcLean.Serialize
open KeyHash.LegacyWriter
open KeyHash.LegacyWriter.Modes
variable {entry x y p : State} {P Q : State → Prop}

/-- The output cursor leads to two more writer calls followed by both
hash finalizations and a checked return to the original caller. -/
def WriterReturn (tx : Tx) (i : Nat) (signed : Script) (method : UInt8) (entry : State)
    (next : State → Prop) : Prop :=
  let prev := outputs tx.body i (outputCount tx.body i method.toUInt32) method signed
  let bytes := Modes.message tx.body i signed.code.val method
  WriterOutputs tx i signed method entry fun s =>
    WriteThrough prev (Codec.encode tx.body.lockTime) (coreRV64SignatureHashBase + 726)
      s fun back =>
        WriteThrough (prev ++ Codec.encode tx.body.lockTime) (Codec.encode method.toUInt32)
          (coreRV64SignatureHashBase + 740) back fun out =>
            out.pc = coreRV64SignatureHashBase + 740 ∧ Sending entry tx.body i method bytes out ∧
            KeyHash.LegacyWriter.DigestThrough entry bytes out fun x =>
              MessagePost entry x
                (Script.Sighash.legacy signed.code.val tx i method.toUInt32) ∧ next x

/-- Every ordinary writer return has the selected legacy digest and
restores the actual checker frame that requested it. -/
theorem writerReturn
    (h : HashCall (supplied := caller tx i coin) method script signed.code.val base entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (next : ∀ {t}, MessagePost entry t
      (Script.Sighash.legacy signed.code.val tx i method.toUInt32) → P t) :
    WriterReturn tx i signed method entry P := by
  let _ := caller tx i coin
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have image := h.source.image
  have size := h.source.size
  have bound :
      (outputs tx.body i (outputCount tx.body i method.toUInt32) method signed).length ≤
        2 ^ 30 :=
    Spend.LegacySigning.output_bound limits h.source.held.1.bound _
  apply writerOutputs h limits selected regular
  intro s pc live
  have mode : entry.regs 14 = word method.toNat := h.args.2.2.2.2.2.2.1
  apply (live.lockTime image size limits selected pc (by omega)).extend
  rintro back ⟨link, after⟩
  have lock : (Codec.encode tx.body.lockTime).length = 4 := encodeBitVecLE_length _ _
  apply (after.tag image size mode link (by rw [List.length_append, lock]; omega)).extend
  rintro out ⟨target, fed⟩
  have complete := Spend.LegacySigning.code_complete valid regular h.source.tokens
  rw [outputs, complete] at fed
  refine ⟨target, fed, ?_⟩
  apply (fed.doubleHash image size h.source.guard h.args target
    (Modes.message_fits limits h.source.held.1.bound h.source.tokens valid regular)).extend
  intro x post _
  have current : MessagePost entry x
      (Script.Sighash.legacy signed.code.val tx i method.toUInt32) := by
    rw [Script.Sighash.legacy_eq_digest _ tx valid
      (fun isSingle => Nat.lt_of_not_ge fun le => regular ⟨isSingle, le⟩)]
    exact post
  exact ⟨current, next current⟩

/-- An admitted writer history returns the independently computed digest
to the same method and satisfies the postcondition. -/
theorem WriterReturn.witness (path : WriterReturn tx i signed method entry P) :
    ∃ x, MessagePost entry x
      (Script.Sighash.legacy signed.code.val tx i method.toUInt32) ∧ P x := by
  obtain ⟨_, lock⟩ := WriterOutputs.witness path
  obtain ⟨_, _, _, _, _, methodWrite⟩ := lock.witness
  obtain ⟨_, _, _, _, _, _, _, run⟩ := methodWrite.witness
  obtain ⟨x, _, post, ok⟩ := run.witness
  exact ⟨x, post, ok⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
