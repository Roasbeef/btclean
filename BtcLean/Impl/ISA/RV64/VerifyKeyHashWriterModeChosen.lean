import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeSelected

/-!
  # One complete RV64 selected input record

  One continuation keeps both outpoint fields, the two script
  passes, the CompactSize call, the payload and the sequence in order.

  Checked claims:
  * Each service request admits a successor on the same path.
  * The checked writes produce the complete next signing prefix.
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

variable {tx : Tx} {coin : Coin} {input : TxIn} {P Q : State → Prop}

/-- The body of one selected iteration, including all responses. -/
def ChosenThrough (bytes code : List UInt8) (input : TxIn) (method : UInt8)
    (s : State) (next : State → Prop) : Prop :=
  PairThrough bytes input method s fun back =>
    ScriptThrough (pointBytes bytes input) code input back next

/-- A continuation from this iteration retains all original calls. -/
theorem ChosenThrough.extend (h : ChosenThrough bytes hash input method s P)
    (step : ∀ {out}, P out → Q out) : ChosenThrough bytes hash input method s Q :=
  PairThrough.extend h fun script => script.extend step

/-- Each selected iteration has a final successor. -/
theorem ChosenThrough.witness (h : ChosenThrough bytes hash input method s P) :
    ∃ out, P out := by
  obtain ⟨_, script⟩ := PairThrough.witness h
  exact script.witness

/-- The script-bearing input contributes its entire effective
record and reaches the successor at the effective count test. -/
theorem Cursor.chosen (size : hash.length = 20)
    (h : Cursor entry tx.body i j method (records tx.body i j method hash signature size) s)
    (source : ScriptSource (supplied := caller tx i coin) hash
      (Spend.keyHashCode hash signature) entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (active : j < inputCount tx.body method.toUInt32)
    (pc : s.pc = coreRV64SignatureHashBase + 312) (indirect : Offset method i s.mem)
    (chosen : j = selectedInput i method.toUInt32) :
    ChosenThrough (records tx.body i j method hash signature size)
      (Spend.keyHashCode hash signature) input method s
      (Position entry tx.body i (j + 1) method
        (records tx.body i (j + 1) method hash signature size)) := by
  let supplied := caller tx i coin
  obtain ⟨valid, eq⟩ := List.getElem?_eq_some_iff.mp selected
  have same := (Core.Legacy.inputSource_selected active).mpr chosen
  have pair := h.writePoint size source.image limits selected active pc indirect
  dsimp only at pair
  simp only [same, eq] at pair
  apply pair.extend
  rintro back ⟨next, off, live⟩
  exact live.script size source limits selected next off active chosen

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
