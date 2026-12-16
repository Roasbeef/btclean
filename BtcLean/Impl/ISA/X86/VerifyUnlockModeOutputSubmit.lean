import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputAmount
import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputCountReach

/-!
  # The original or substituted output amount

  Only effective positions are submitted and the selected output
  always retains its original value.

  Checked claims:
  * The SHA receiver gains exactly the effective amount before the size call.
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
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}
open Core.Legacy (inputPrefix selectedInput_valid)

variable {choices : Nat → Fin 5 → Memory} {size : hash.length = 20} {finish : State}

open Eval.RowWriter
variable {blank : Bool}

/-- Both call paths and the amount reply are observed at the same
effective position. -/
def ModeAmount (method : UInt8) (body : TxBody) (i j : Nat) (bytes : List UInt8)
    (x : TxOut) (s out : State) (scratch : Memory) : Prop :=
  ∃ call start,
    ModeRowCall method (substitutes method i j) s call j
      (Core.Legacy.outputCount body i method.toUInt32) ∧
    CheckedTrace permissions call start ∧
    RowWrite start out (coreAMD64OutputWriterBase + 45) bytes (Codec.encode x.value) scratch

/-- Every active position reaches the amount return with the eight
bytes from the independent effective output. -/
theorem ModeOutputPosition.submit
    (h : ModeOutputPosition method body i coin hash signature size j s)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (active : j < Core.Legacy.outputCount body i method.toUInt32) (scratch : Memory) :
    let valid := active.trans_le (Core.Legacy.outputCount_valid regular)
    let x := Core.Legacy.outputValue i j method.toUInt32 (body.outputs.val[j]'valid)
    let bytes := modeOutputBytes method body i hash signature size j
    ∃ out, ModeAmount method body i j bytes x s out scratch ∧
      out.pc = coreAMD64OutputWriterBase + 45 ∧
      OutputFrame (rowHeap (substitutes method i j) s.mem) out.mem ∧
      ModeRowLive method (substitutes method i j) body i coin j
        (bytes ++ Codec.encode x.value) out := by
  intro valid x bytes
  obtain ⟨call, start, enter, save, pc, receiver, count, copied, frame, live⟩ :=
    h.save regular active
  have fits : bytes.length + (Codec.encode x.value).length < 2 ^ 64 := by
    have short : bytes.length ≤ 2 ^ 24 :=
      Spend.SerializerOutputs.bound (i := i) (sig := signature) (method := method.toUInt32)
        h.live.source.limits size j
    have width : (Codec.encode x.value).length = 8 := encodeBitVecLE_length _ _
    omega
  have amount : readLE start.mem rowSP 8 = x.value.toBitVec :=
    copied.trans (h.live.source.amount valid)
  obtain ⟨out, run, site, kept, next⟩ := live.amount pc receiver count amount fits scratch
  exact ⟨out, ⟨call, start, enter, save, run⟩, site, frame.trans kept.outer, next⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
