import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputWalk

/-!
  # Completing the output loop

  No output is read beyond the effective length, including NONE.

  Checked claims:
  * Every count return reaches the lock-time entry with the exact output prefix.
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

/-- From the count return, the checked loop commits the measured
effective output vector and rejoins the lock-time path. -/
structure ModeOutputsWritten (method : UInt8) (body : TxBody) (i : Nat) (coin : Coin)
    (hash signature : List UInt8) (size : hash.length = 20)
    (work : Nat → Fin 4 → Memory) (s out : State) : Prop where
  /-- The count test and all active output calls form a connected path. -/
  path : ∃ y, CheckedTrace permissions s y ∧
    Nonempty (ModeOutputTrace method body i hash signature size work y
      (Core.Legacy.outputCount body i method.toUInt32) out)
  /-- No memory outside the stack and receiver area is changed. -/
  frame : Scan.Framed s.mem out.mem (scratchAt (countLink true)) 4944
  /-- The next instruction starts the lock-time write. -/
  pc : out.pc = coreAMD64SignatureHashBase + 981
  /-- All effective rows precede lock time in the receiver. -/
  live : ModeOutputCursor method body i coin hash signature size
    (Core.Legacy.outputCount body i method.toUInt32) out

/-- The checked count return admits every assignment of per-row scratch. -/
theorem ModeOutputCount.writeOutputs
    (h : ModeOutputCount method body i coin hash signature size start s first second)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (work : Nat → Fin 4 → Memory) :
    ∃ out, ModeOutputsWritten method body i coin hash signature size work s out := by
  obtain ⟨y, path, mem, pos⟩ := h.position regular
  obtain ⟨out, trace, frame, live, site⟩ := pos.walk regular le_rfl work
  rw [ite_eq_left rfl] at site
  rw [mem] at frame
  exact ⟨out, ⟨y, path, trace⟩, frame, site, live⟩


end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
