import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputSlots

/-!
  # Current row arguments and caller

  Only earlier SINGLE rows substitute the local. The original
  vector, selected transaction and full method remain available.

  Checked claims:
  * The selected source survives the possible local initialization.
  * A live row identifies its own link and script source.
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

/-- The local output lies inside the outer footprint, strictly
outside the original transaction and the saved control fields. -/
theorem ModeOutputSource.install (h : ModeOutputSource method body i coin m) (blank : Bool) :
    ModeOutputSource method body i coin (rowHeap blank m) := by
  have wr : UserSpan permissions.writable (hashSP + 512) 40 :=
    writable (by decide) (by decide)
  have frame := rowHeap_local m blank
  refine ⟨h.limits, h.valid, fun a inside => ?_,
    ⟨frame.mapped (Eval.Payload.textAway wr h.text.2) h.text.1, h.text.2⟩,
    h.writers.after frame wr, h.images.after frame wr, ?_, ?_⟩
  · have gap : DisjointRead (hashSP + 512) 40 a 1 := by
      unfold Core.Legacy.region at inside
      apply separate
      · decide
      · omega
      · change 0x272d0 + 40 ≤ a.toNat ∨ a.toNat + 1 ≤ 0x272d0
        omega
    have same := frame _ _ gap
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
    refine Eq.trans ?_ (h.caller a inside)
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  · unfold Scan.Framed at frame
    simpa (disch := exact separate (by decide) (by decide) (by decide)) only
      [ModeFlags, frame] using h.flags
  rw [frame _ 8 (separate (by decide) (by decide) (by decide)), h.guard,
    frame _ 8 (separate (by decide) (by decide) (by decide))]

/-- The row helper retains the same source, registers and effective
stream as its caller while the amount, size and payload are submitted. -/
structure ModeRowLive (method : UInt8) (blank : Bool) (body : TxBody) (i : Nat) (coin : Coin)
    (j : Nat) (bytes : List UInt8) (s : State) : Prop where
  /-- The position is an original row index even before substitution. -/
  active : j < body.outputs.val.length
  /-- The original inputs and code remain in memory. -/
  source : ModeOutputSource method body i coin s.mem
  /-- The outer caller link and slots are still readable. -/
  saved : ModeRowSlots blank s.mem j
  /-- The current script object and receiver are in callee-saved registers. -/
  args : s.regs 3 = rowArg blank j ∧ s.regs 5 = writerContext
  /-- The outer count and SINGLE flag survive the helper call. -/
  kept : s.regs 4 = rowSP ∧ s.regs 12 = word (Core.Legacy.outputCount body i method.toUInt32) ∧
    s.regs 13 = writerContext ∧ (s.regs 14).truncate 8 = singleFlag method ∧
    s.regs 15 = transaction ∧ s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- The local script remains empty whenever it was initialized. -/
  marker : blank → readLE s.mem (hashSP + 548) 4 = 0
  /-- The SHA receiver holds exactly this prefix. -/
  data : Core.Sha.Buffered s.mem writerContext bytes

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
