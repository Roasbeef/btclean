import BtcLean.Impl.ISA.RV64.VerifyBackupWriterImage
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeInputs

/-!
  # The original RV64 call writes the selected input range

  The writer can start at its own linked entry. It needs no premise
  about which flag bits the locking interpreter tested before the call.

  Checked claims:
  * The version and compact count precede all measured input rows.
  * The output continuation has a concrete admitted response history.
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
open Core.Legacy (inputCount)
open BtcLean.Script.Sighash (isSingle)
open BtcLean.Serialize
open KeyHash.LegacyWriter
open KeyHash.LegacyWriter.Modes
variable {entry x y p : State} {size : hash.length = 20} {P Q : State → Prop}

/-- The version write, count encoding and input loop of the same call
lead through the actual request and reply states to the output test. -/
def WriterInputs (tx : Tx) (i : Nat) (hash left : List UInt8) (method : UInt8)
    (size : hash.length = 20) (entry : State) (next : State → Prop) : Prop :=
  let n := inputCount tx.body method.toUInt32
  VersionPath tx i hash left method entry fun s =>
    ∃ call, CountSite tx.body i method entry s call ∧
      CompactThrough (Codec.encode tx.body.version) n (countLink method) call fun back =>
        ∃ out start, CheckedTrace permissions back out ∧ AtInputs tx.body i method entry out ∧
          CheckedTrace permissions out start ∧ start.pc = coreRV64SignatureHashBase + 312 ∧
          Rows tx.body i method hash left size 0 n start fun t =>
            t.pc = coreRV64SignatureHashBase + 690 ∧
            Cursor entry tx.body i n method (records tx.body i n method hash left size) t ∧ next t

/-- Every ordinary method serializes the requested input range from the
transaction of this exact call, for every admissible writer response. -/
theorem writerInputs
    (h : AtSignatureHash (supplied := caller tx i coin)
      hash left right ptr address array r rs method b entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (next : ∀ {t : State}, t.pc = coreRV64SignatureHashBase + 690 →
      Cursor entry tx.body i (inputCount tx.body method.toUInt32) method
        (records tx.body i (inputCount tx.body method.toUInt32) method hash left size) t → P t) :
    WriterInputs tx i hash left method size entry P := by
  let _ := caller tx i coin
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have image := h.memory.inputs.image
  obtain ⟨a, c, branch, live, req, arg, reply, resume⟩ :=
    submitVersion h limits selected size regular
  refine ⟨a, c, branch, live, req, arg, reply, ?_⟩
  intro s sent
  have count := (resume s sent).1
  obtain ⟨call, site⟩ := count.call image h.memory.inputs.guard size limits selected
  refine ⟨count, call, site, (site.call.run (site.live.writes.image image) size).extend ?_⟩
  intro back post _
  obtain ⟨out, edge, ready⟩ := site.resume image size limits valid post
  obtain ⟨start, path, pc, rows⟩ := writeInputs size ready (scriptSource h size) limits selected
  refine ⟨out, start, edge, ready, path, pc, rows.extend ?_⟩
  rintro t ⟨exit, cursor⟩
  exact ⟨exit, cursor, next exit cursor⟩

/-- The admitted version, count and input replies reach a concrete
output test satisfying the supplied continuation. -/
theorem WriterInputs.witness (path : WriterInputs tx i hash left method size entry P) :
    ∃ t, P t := by
  obtain ⟨_, _, _, _, _, _, ⟨s, sent⟩, resume⟩ := path
  obtain ⟨_, _, _, counted⟩ := resume s sent
  obtain ⟨_, _, _, _, _, _, _, _, rows⟩ := counted.witness
  obtain ⟨t, _, _, ok⟩ := rows.witness
  exact ⟨t, ok⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
