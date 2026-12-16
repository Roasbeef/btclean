import BtcLean.Impl.ISA.X86.VerifyUnlockModeDifferent

/-!
  # Selecting the complete input record

  Each row keeps the original source supplied by the indexed vector.
  The selected row can differ from that index only under ANYONECANPAY.

  Checked claims:
  * The selected and nonselected cases both advance one effective row.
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

/-- The checked row uses the original input at the effective source
position and keeps the actual caller for the next row. -/
def ModeRow (method : UInt8) (body : TxBody) (i j : Nat) (bytes code : List UInt8)
    (scratch : Fin 5 → Memory) (s out : State) : Prop :=
  ∃ x, body.inputs.val[inputSource i j method.toUInt32]? = some x ∧
    if j = selectedInput i method.toUInt32 then
      ModeChosen method body i j bytes code x scratch s out
    else ModeOther method body i j bytes x scratch s out

/-- Either record preserves the outer caller's entire protected interval. -/
theorem ModeRow.frame (h : ModeRow method body i j bytes data work s out) :
    InputFrame s.mem out.mem := by
  obtain ⟨_, _, record⟩ := h
  split at record <;> exact record.frame

/-- The branch after the sequence checks the new effective index. -/
theorem ModeRow.site (h : ModeRow method body i j bytes data work s out) :
    InputAt body (j + 1) method out := by
  obtain ⟨_, _, record⟩ := h
  split at record
  · exact .ofSite record.site
  exact record.site

/-- The caller writes exactly the next effective row under all
permitted writer replies for this record. -/
theorem ModeCursor.step (size : hash.length = 20)
    (h : ModeCursor method body i coin hash signature j
      (modeBytes method body i hash signature size j) s)
    (site : InputAt body j method s)
    (saved : anyoneCanPay method.toUInt32 → readLE s.mem (hashSP + 72) 8 = word (104 * i))
    (active : j < inputCount body method.toUInt32) (scratch : Fin 5 → Memory) :
    ∃ out, ModeRow method body i j (modeBytes method body i hash signature size j)
      (Spend.keyHashCode hash signature) scratch s out ∧
      ModeCursor method body i coin hash signature (j + 1)
        (modeBytes method body i hash signature size (j + 1)) out := by
  rw [InputAt, ite_eq_left active] at site
  by_cases selected : j = selectedInput i method.toUInt32
  · obtain ⟨out, run, next⟩ := h.chosenAt size site saved active selected scratch
    refine ⟨out, ⟨(body.inputs.val[i]'h.source.valid), ?_,
      by rw [ite_eq_left selected]; exact run⟩, next⟩
    rw [(inputSource_selected active).mpr selected]
    exact List.getElem?_eq_getElem h.source.valid
  obtain ⟨out, run, next⟩ := h.other size site active selected scratch
  exact ⟨out, ⟨_, List.getElem?_eq_getElem (inputSource_valid h.source.valid active),
    by rw [ite_eq_right selected]; exact run⟩, next⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
