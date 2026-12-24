import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOther

/-!
  # The complete nonselected RV64 input record

  Only the full vector can have a nonselected input. Both original
  field loads then use the ordinary cursor rather than the signed row.

  Checked claims:
  * The empty script and chosen sequence give the entire next signing prefix.
  * The caller re-enters the loop or exits with both counters advanced.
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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script : List UInt8}
  {signed : Script} {base : Word}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)

variable {tx : Tx} {coin : Coin} {input : TxIn}

/-- The two outpoint calls and empty script write are followed
by the checked sequence branch on the saved signing mode. -/
theorem Cursor.other (size : script.length ≤ 10000)
    (h : Cursor entry tx.body i j method (records tx.body i j method signed) s)
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee) (limits : Spend.TxLimits tx.body)
    (small : signed.code.val.length ≤ 10000)
    (selected : tx.body.inputs.val[i]? = some input)
    (active : j < inputCount tx.body method.toUInt32)
    (pc : s.pc = coreRV64SignatureHashBase + 312)
    (other : j ≠ selectedInput i method.toUInt32) :
    let valid := (List.getElem?_eq_some_iff.mp selected).choose
    let pos := Core.Legacy.inputSource_valid valid active
    let x := tx.body.inputs.val[inputSource i j method.toUInt32]'pos
    OtherThrough (records tx.body i j method signed) x method s
      (Position entry tx.body i (j + 1) method
        (records tx.body i (j + 1) method signed)) := by
  let supplied := caller tx i coin
  intro valid pos x
  have full : ¬anyoneCanPay method.toUInt32 := by
    intro one
    simp only [inputCount, ite_eq_left one] at active
    apply other
    rw [selectedInput, ite_eq_left one]
    omega
  have row : j < tx.body.inputs.val.length := by simpa [inputSource, full] using pos
  have ne : j ≠ i := by simpa [selectedInput, full] using other
  have fits : (records tx.body i j method signed).length ≤ 2 ^ 29 :=
    Spend.LegacySigning.input_bound limits small j
  apply (h.writePoint size image limits small selected active pc
    (fun one => (full one).elim)).extend
  rintro mid ⟨atTest, _, live⟩
  rw [pointReturn, ite_eq_right full] at atTest
  apply (live.skip image guard size (valid.trans_le limits.inputs)
    (row.trans_le limits.inputs) ne atTest (by rw [pointBytes_length]; omega)).extend
  rintro call ⟨site, saved, current⟩
  have room : (pointBytes (records tx.body i j method signed) x ++
      CompactSize.encode 0).length + 4 < 2 ^ 64 := by
    rw [List.length_append, pointBytes_length, show (CompactSize.encode 0).length = 1 by rfl]
    omega
  rw [otherBytes valid row full ne]
  by_cases clear : clears method
  · rw [ite_eq_left clear] at site
    simp only [ite_eq_left clear]
    simpa only [x, inputSource, ite_eq_right full] using
      current.clear site image size limits active room
  rw [ite_eq_right clear] at site
  simp only [ite_eq_right clear, inputSource, ite_eq_right full, x]
  have run := current.writeSequence site (saved clear) image size limits selected active row room
  simpa only [x, inputSource, ite_eq_right full] using run

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
