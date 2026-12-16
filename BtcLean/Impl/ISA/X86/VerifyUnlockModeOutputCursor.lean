import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputSource
import BtcLean.Impl.ISA.Core.LegacyOutputProgress

/-!
  # The measured output prefix

  A zero count may skip the register test entirely. When the caller
  takes that test it retains the same count in R12.

  Checked claims:
  * Every valid output cursor agrees with the independent preimage.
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

/-- The signing stream through the first j effective outputs. -/
def modeOutputBytes (method : UInt8) (body : TxBody) (i : Nat) (hash signature : List UInt8)
    (size : hash.length = 20) (j : Nat) : List UInt8 :=
  Spend.SerializerOutputs.bytes
    (Spend.LegacySigning.modified body i (Spend.LegacyInputs.keyHashScript hash signature size)
      method.toUInt32) j

/-- The live registers at each return to the count test or the end of a row. -/
def ModeOutputRegs (method : UInt8) (s : State) (n : Nat) : Prop :=
  s.regs 4 = hashSP ∧ s.regs 15 = transaction ∧ s.regs 13 = writerContext ∧
    (¬isNone method.toUInt32 → s.regs 12 = word n) ∧
      s.fsBase = 0x6000 ∧ s.directionFlag = false

/-- The caller and current SHA prefix after any effective outputs. -/
structure ModeOutputCursor (method : UInt8) (body : TxBody) (i : Nat) (coin : Coin)
    (hash signature : List UInt8) (size : hash.length = 20) (j : Nat) (s : State) : Prop where
  /-- The original source and mode are intact. -/
  source : ModeOutputSource method body i coin s.mem
  /-- The loop keeps its count whenever it has to test it. -/
  regs : ModeOutputRegs method s (Core.Legacy.outputCount body i method.toUInt32)
  /-- All complete fields are present in the original receiver. -/
  stream : Core.Sha.Buffered s.mem writerContext
    (modeOutputBytes method body i hash signature size j)

/-- The measured count and receiver agree with the independent prefix
at every valid output cursor. -/
theorem ModeOutputCursor.prefix
    (h : ModeOutputCursor method body i coin hash signature size j s)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (fit : j ≤ Core.Legacy.outputCount body i method.toUInt32) :
    let len := (modeOutputBytes method body i hash signature size j).length
    readLE s.mem (writerContext + 96) 8 = word len ∧
    Core.Sha.Buffered s.mem writerContext
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i
        method.toUInt32).take len) := by
  refine ⟨h.stream.count, ?_⟩
  rw [modeOutputBytes, Core.Legacy.output_take h.source.valid regular size fit]
  exact h.stream

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
