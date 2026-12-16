import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptRow

/-!
  # The script-bearing RV64 input under any signing method

  Even when only one record remains, Core reads the script of the
  selected original input and retains its original sequence.

  Checked claims:
  * The independently signed record uses the selected sequence.
  * The linked scans, CompactSize, payload and sequence writes leave
    the exact prefix through the selected input.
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

variable {tx : Tx} {coin : Coin} {input : TxIn}

/-- The selected source and its output number, script and unchanged
sequence extend the independent signing prefix at this position. -/
theorem selectedBytes (selected : body.inputs.val[i]? = some input)
    (active : j < inputCount body method.toUInt32) (chosen : j = selectedInput i method.toUInt32)
    (size : hash.length = 20) :
    let code := Spend.keyHashCode hash signature
    records body i (j + 1) method hash signature size =
      pointBytes (records body i j method hash signature size) input ++
        CompactSize.encode (UInt64.ofNat code.length) ++ code ++ Codec.encode input.sequence := by
  intro code
  obtain ⟨valid, eq⟩ := List.getElem?_eq_some_iff.mp selected
  rw [records, Core.Legacy.record_step valid _ active]
  have same := (Core.Legacy.inputSource_selected active).mpr chosen
  simp only [same, eq]
  simp only [Core.Legacy.inputSequence, chosen, BEq.rfl, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The selected script and sequence both refer to the same
original input despite any change in serialized position. -/
theorem Cursor.script (size : hash.length = 20)
    (h : Cursor entry tx.body i j method
      (pointBytes (records tx.body i j method hash signature size) input) s)
    (source : ScriptSource (supplied := caller tx i coin) hash
      (Spend.keyHashCode hash signature) entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (pc : s.pc = pointReturn method)
    (off : anyoneCanPay method.toUInt32 → readLE s.mem hashFrame 8 = word (104 * i))
    (active : j < inputCount tx.body method.toUInt32)
    (chosen : j = selectedInput i method.toUInt32) :
    ScriptThrough (pointBytes (records tx.body i j method hash signature size) input)
      (Spend.keyHashCode hash signature) input s
      (Position entry tx.body i (j + 1) method
        (records tx.body i (j + 1) method hash signature size)) := by
  let supplied := caller tx i coin
  obtain ⟨valid, eq⟩ := List.getElem?_eq_some_iff.mp selected
  have fits : (records tx.body i j method hash signature size).length ≤ 2 ^ 22 :=
    Spend.SerializerInputs.bound limits size j
  have bound := source.bound.2
  have room : (CompactSize.encode (UInt64.ofNat
      (Spend.keyHashCode hash signature).length)).length = 1 := by
    rw [Spend.keyHashCode_length size]
    split <;> rfl
  apply (h.scan source pc off chosen (by rw [pointBytes_length]; omega)).extend
  intro scanned done
  apply (done.write source (by rw [List.length_append, pointBytes_length]; omega)).extend
  rintro after ⟨next, slot, live⟩
  have result := live.writeSequence next slot source.image size limits selected active valid (by
    rw [List.length_append, List.length_append, pointBytes_length]
    omega)
  dsimp only at result
  rw [eq] at result
  rw [selectedBytes selected active chosen size]
  exact result

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
