import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeChosen
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeDifferent

/-!
  # Selection and completion of each RV64 input

  The effective position determines the original source. The two
  input paths differ in their script and sequence handling.

  Checked claims:
  * Every active input completes one ordered iteration.
  * Every continuation keeps that same selected or nonselected branch.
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

variable {input : TxIn} {tx : Tx} {coin : Coin} {P Q : State → Prop}

/-- Each iteration selects a real original input and runs the same
checked outpoint, script and sequence calls for its position. -/
def Iteration (body : TxBody) (i j : Nat) (method : UInt8) (bytes code : List UInt8)
    (s : State) (next : State → Prop) : Prop :=
  j < inputCount body method.toUInt32 ∧
    ∃ x, body.inputs.val[inputSource i j method.toUInt32]? = some x ∧
      if j = selectedInput i method.toUInt32 then ChosenThrough bytes code x method s next
      else OtherThrough bytes x method s next

/-- A postcondition follows all replies on the same selected branch. -/
theorem Iteration.extend (h : Iteration body i j method bytes hash s P)
    (step : ∀ {out}, P out → Q out) : Iteration body i j method bytes hash s Q := by
  obtain ⟨active, x, get, run⟩ := h
  refine ⟨active, x, get, ?_⟩
  split at run <;> rename_i choose
  · rw [ite_eq_left choose]
    exact run.extend step
  rw [ite_eq_right choose]
  exact run.extend step

/-- Every reached input path admits at least one successor. -/
theorem Iteration.witness (h : Iteration body i j method bytes hash s P) : ∃ out, P out := by
  obtain ⟨_, _, _, run⟩ := h
  split at run <;> exact run.witness

/-- The current cursor selects the actual source and advances one
position with the exact next independent prefix. -/
theorem Position.step (size : hash.length = 20)
    (h : Position entry tx.body i j method (records tx.body i j method hash signature size) s)
    (source : ScriptSource (supplied := caller tx i coin) hash
      (Spend.keyHashCode hash signature) entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (active : j < inputCount tx.body method.toUInt32) :
    Iteration tx.body i j method (records tx.body i j method hash signature size)
      (Spend.keyHashCode hash signature) s
      (Position entry tx.body i (j + 1) method
        (records tx.body i (j + 1) method hash signature size)) := by
  let supplied := caller tx i coin
  obtain ⟨pc, live, off⟩ := h
  rw [ite_eq_left active] at pc
  refine ⟨active, ?_⟩
  by_cases chosen : j = selectedInput i method.toUInt32
  · rw [(Core.Legacy.inputSource_selected active).mpr chosen]
    refine ⟨input, selected, ?_⟩
    rw [ite_eq_left chosen]
    exact live.chosen size source limits selected active pc (off active) chosen
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have pos := Core.Legacy.inputSource_valid valid active
  refine ⟨_, List.getElem?_eq_getElem pos, ?_⟩
  rw [ite_eq_right chosen]
  exact live.other size source.image source.guard limits selected active pc chosen

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
