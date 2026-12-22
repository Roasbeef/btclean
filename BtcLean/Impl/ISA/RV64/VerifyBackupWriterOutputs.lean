import BtcLean.Impl.ISA.RV64.VerifyBackupWriterInputs
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputsReach

/-!
  # The output loop of the selected RV64 signing call

  The compact count and the output loop use the mode selected at this
  call. NONE, SINGLE and the remaining modes share the same continuation.

  Checked claims:
  * Each reply reaches the serialization of this transaction's lock time.
  * The permitted response histories are inhabited.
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

/-- Both compact counts and both serialization loops belong to the same
signature hash invocation and lead to the original lock time. -/
def WriterOutputs (tx : Tx) (i : Nat) (hash left : List UInt8) (method : UInt8)
    (size : hash.length = 20) (entry : State) (next : State → Prop) : Prop :=
  let bytes := records tx.body i (inputCount tx.body method.toUInt32) method hash left size
  let n := outputCount tx.body i method.toUInt32
  WriterInputs tx i hash left method size entry fun s =>
    ∃ call, CheckedTrace permissions s call ∧ Sending entry tx.body i method bytes call ∧
      CompactThrough bytes n (outputLink method) call fun t =>
        Sending entry tx.body i method (outputs tx.body i 0 method hash left size) t ∧
        ∃ first, CheckedTrace permissions t first ∧
          OutputRows tx.body i method hash left size 0 n first fun out =>
            out.pc = coreRV64SignatureHashBase + 710 ∧
            Sending entry tx.body i method (outputs tx.body i n method hash left size) out ∧
            next out

/-- Under the original hash-type word each count response starts the
correct output walk and every walk reaches the lock-time load. -/
theorem writerOutputs
    (h : AtSignatureHash (supplied := caller tx i coin)
      hash left right ptr address array r rs method b entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (next : ∀ {t : State}, t.pc = coreRV64SignatureHashBase + 710 →
      Sending entry tx.body i method
        (outputs tx.body i (outputCount tx.body i method.toUInt32) method hash left size) t →
      P t) :
    WriterOutputs tx i hash left method size entry P := by
  let _ := caller tx i coin
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have image := h.memory.inputs.image
  apply writerInputs h limits selected size regular
  intro s pc cursor
  obtain ⟨call, run, live, ready⟩ :=
    cursor.outputSite pc image h.memory.inputs.guard limits selected regular
  refine ⟨call, run, live, (ready.run (live.writes.image image) size).extend ?_⟩
  intro t post _
  have sent := live.countReturned valid regular post
  obtain ⟨first, path, pos, start⟩ := sent.first image size limits regular post.pc
  have init : AtOutput entry tx.body i 0 method (outputs tx.body i 0 method hash left size)
      first := ⟨.inl pos, start⟩
  refine ⟨sent, first, path, (init.walk image h.memory.inputs.guard limits selected
    regular (by rw [Nat.zero_add])).extend ?_⟩
  intro out finished
  rw [Nat.zero_add] at finished
  exact ⟨finished.1.exit, finished.2, next finished.1.exit finished.2⟩

/-- One admissible sequence of writer replies reaches the lock-time
continuation on this same entry. -/
theorem WriterOutputs.witness (path : WriterOutputs tx i hash left method size entry P) :
    ∃ t, P t := by
  obtain ⟨_, _, _, _, counted⟩ := WriterInputs.witness path
  obtain ⟨_, _, _, _, _, rows⟩ := counted.witness
  obtain ⟨t, _, _, ok⟩ := rows.witness
  exact ⟨t, ok⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
