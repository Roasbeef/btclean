import BtcLean.Impl.ISA.X86.VerifyUnlockModePointAt
import BtcLean.Impl.ISA.X86.VerifyUnlockModeChosenBytes

/-!
  # Following a whole selected input on x86-64

  The two paths agree on the stored source offset before reading the
  selected script. Both end at the effective count comparison.

  Checked claims:
  * Every choice of five scratch memories extends the stream by the selected record.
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

/-- Either active loop entry writes the complete selected record
from its original source, advancing the effective cursor by one. -/
theorem ModeCursor.chosenAt (size : hash.length = 20)
    (h : ModeCursor method body i coin hash signature j
      (modeBytes method body i hash signature size j) s)
    (site : InputStartAt method s)
    (saved : anyoneCanPay method.toUInt32 → readLE s.mem (hashSP + 72) 8 = word (104 * i))
    (active : j < inputCount body method.toUInt32)
    (selected : j = selectedInput i method.toUInt32) (scratch : Fin 5 → Memory) :
    let prior := modeBytes method body i hash signature size j
    ∃ out, ModeChosen method body i j prior (Spend.keyHashCode hash signature)
      (body.inputs.val[i]'h.source.valid) scratch s out ∧
      ModeCursor method body i coin hash signature (j + 1)
        (modeBytes method body i hash signature size (j + 1)) out := by
  intro prior
  let row := body.inputs.val[i]'h.source.valid
  obtain ⟨mid, last, record, live⟩ :=
    h.pointAt size site saved active (scratch 0) (scratch 1)
  obtain ⟨arm, path, site, frame, offset, ready⟩ := live.choose record.pc record.2.2 active
  have same := (inputSource_selected active).mpr selected
  simp only [same] at offset record ready
  rw [ite_eq_left selected] at site
  have limit : (pointChunk prior row).length ≤ 2 ^ 22 + 36 := by
    rw [pointChunk_size]
    exact Nat.add_le_add_right (Spend.SerializerInputs.bound h.source.limits size j) _
  obtain ⟨wrote, script, slot, after⟩ :=
    ready.writeScript site offset limit (scratch 2) (scratch 3)
  obtain ⟨back, posted, complete⟩ :=
    after.writeSequence script.site slot h.source.valid (chosenRoom size limit signature)
      (scratch 4)
  obtain ⟨out, trace, dst, sameMem, next⟩ := complete.advance posted.pc active
  refine ⟨out, ⟨mid, last, arm, wrote, back, record, path, site, frame, script, posted, trace,
    dst, sameMem⟩, ?_⟩
  rw [modeBytes_chosen h.source.valid size active selected]
  exact next

/-- One selected iteration writes its outpoint, the checked script size
and data, and the original sequence. Only the effective index increments. -/
theorem ModeCursor.chosen (size : hash.length = 20)
    (h : ModeCursor method body i coin hash signature j
      (modeBytes method body i hash signature size j) s)
    (pc : s.pc = coreAMD64SignatureHashBase + 324)
    (saved : anyoneCanPay method.toUInt32 → readLE s.mem (hashSP + 72) 8 = word (104 * i))
    (active : j < inputCount body method.toUInt32)
    (selected : j = selectedInput i method.toUInt32) (scratch : Fin 5 → Memory) :
    let prior := modeBytes method body i hash signature size j
    ∃ out, ModeChosen method body i j prior (Spend.keyHashCode hash signature)
      (body.inputs.val[i]'h.source.valid) scratch s out ∧
      ModeCursor method body i coin hash signature (j + 1)
        (modeBytes method body i hash signature size (j + 1)) out :=
  h.chosenAt size (.inl pc) saved active selected scratch

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
