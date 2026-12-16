import BtcLean.Impl.ISA.X86.VerifyUnlockModeOther

/-!
  # Executing one nonselected row in the full input vector

  An active nonselected position excludes ANYONECANPAY. Its index is
  therefore also the position in the original input table.

  Checked claims:
  * The verified SHA prefix extends by the modified input under every scratch choice.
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

/-- A nonselected iteration writes the original outpoint, one empty
length byte and the original or cleared sequence in that order. -/
theorem ModeCursor.other (size : hash.length = 20)
    (h : ModeCursor method body i coin hash signature j
      (modeBytes method body i hash signature size j) s)
    (site : InputStartAt method s) (active : j < inputCount body method.toUInt32)
    (other : j ≠ selectedInput i method.toUInt32) (scratch : Fin 5 → Memory) :
    let prior := modeBytes method body i hash signature size j
    let x := body.inputs.val[inputSource i j method.toUInt32]'
      (inputSource_valid h.source.valid active)
    ∃ out, ModeOther method body i j prior x scratch s out ∧
      ModeCursor method body i coin hash signature (j + 1)
        (modeBytes method body i hash signature size (j + 1)) out := by
  intro prior
  have full : ¬anyoneCanPay method.toUInt32 := by
    intro one
    rw [inputCount, ite_eq_left one] at active
    rw [selectedInput, ite_eq_left one] at other
    omega
  have row : j < body.inputs.val.length := by simpa [inputCount, full] using active
  let x := body.inputs.val[j]
  obtain ⟨mid, last, record, live⟩ := h.pointAt size site (fun one => (full one).elim)
    active (scratch 0) (scratch 1)
  simp only [inputSource, ite_eq_right full] at record live ⊢
  have limit : (pointChunk prior x).length + 5 < 2 ^ 64 := by
    have lim : prior.length ≤ 2 ^ 22 := Spend.SerializerInputs.bound h.source.limits size j
    rw [pointChunk_size]
    omega
  obtain ⟨arm, read, posted⟩ := live.writeEmpty record.pc record.2.2 active full other
    (show (pointChunk prior x).length + 3 < 2 ^ 64 by omega) (scratch 2)
  have fit : (pointChunk prior x ++ [0]).length + 4 < 2 ^ 64 := by
    rw [List.length_append, List.length_singleton]
    exact limit
  obtain ⟨out, seq, done⟩ := posted.otherSequence read.site.1 read.site.2 row full fit (scratch 4)
  refine ⟨out, ⟨mid, last, arm, record, read, seq⟩, ?_⟩
  rw [modeBytes_other h.source.valid size row full other]
  exact done

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
