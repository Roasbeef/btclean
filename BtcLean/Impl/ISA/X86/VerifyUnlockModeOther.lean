import BtcLean.Impl.ISA.X86.VerifyUnlockModeOtherSequence
import BtcLean.Impl.ISA.X86.VerifyUnlockModeChosen

/-!
  # A complete nonselected record in the signing stream

  The outpoint comes from the current input. Its script contributes
  a single zero byte, and its sequence depends on the base mode.

  Checked claims:
  * The checked caller and all four submissions encode the effective row.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}

/-- A nonselected input submits four fields. The payload choice
at position three is unused because the script has length zero. -/
def ModeOther (method : UInt8) (body : TxBody) (i j : Nat) (bytes : List UInt8)
    (x : TxIn) (work : Fin 5 → Memory) (s out : State) : Prop :=
  ∃ mid last arm, ModePointWrites method i s mid last j bytes x (work 0) (work 1) ∧
    ModeEmpty method last arm j (pointChunk bytes x) (work 2) ∧
    OtherSequence method body j (pointChunk bytes x ++ [0]) x (work 4) arm out

/-- A nonselected row preserves every protected input and caller slot. -/
theorem ModeOther.frame (h : ModeOther method body i j bytes x work s out) :
    InputFrame s.mem out.mem := by
  obtain ⟨_, _, _, point, empty, next⟩ := h
  exact point.frame.trans (empty.frame.trans next.frame)

/-- The sequence branch reaches a valid next position after the row. -/
theorem ModeOther.site (h : ModeOther method body i j bytes x work s out) :
    InputAt body (j + 1) method out := by
  obtain ⟨_, _, _, _, _, _, _, _, pos, _⟩ := h
  exact pos

/-- The other effective records have zero script length, then the
retained or cleared sequence specified by the original method. -/
theorem modeBytes_other (valid : i < body.inputs.val.length) (size : hash.length = 20)
    (active : j < body.inputs.val.length) (full : ¬anyoneCanPay method.toUInt32)
    (other : j ≠ selectedInput i method.toUInt32) :
    let row := body.inputs.val[j]
    let prior := pointChunk (modeBytes method body i hash signature size j) row
    modeBytes method body i hash signature size (j + 1) =
      prior ++ [0] ++ Codec.encode (if clearSequence method then 0 else row.sequence) := by
  intro row prior
  have small : j < inputCount body method.toUInt32 := by rwa [inputCount, ite_eq_right full]
  unfold modeBytes
  rw [Core.Legacy.record_step valid _ small]
  simp only [inputSource, ite_eq_right full, Core.Legacy.inputSequence,
    show (j == selectedInput i method.toUInt32) = false by simpa using other,
    Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, List.append_nil]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
