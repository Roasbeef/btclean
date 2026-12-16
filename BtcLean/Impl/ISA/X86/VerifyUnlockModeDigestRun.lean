import BtcLean.Impl.ISA.X86.VerifyUnlockModeDigestReturn

/-!
  # All signing choices under one original call

  Version, both loops, trailer and all SHA responses belong to
  the selected checker invocation.

  Checked claims:
  * The earlier caller, input fields and exact digest return together.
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

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {one two lock tag : Memory} {replies : Fin 3 → Memory} {ready endRows message : State}

/-- Every admitted response to the version write leads through all
other signing responses to the original checker and digest. -/
theorem ModeWritten.returnRegular {w : LegacyScratch}
    (version : ModeWritten method tx i coin hash signature key ptr address array
      v u t d ctor back call w.version s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (shape : Spend.HasKeyShape key)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ r y, LegacyRegularReturn tx i coin hash signature key method size ptr address array w
      v u t d ctor back call s r y := by
  obtain ⟨start, counted, count⟩ := version.writeCount limits selected size bound
    (w.inputCount 0) (w.inputCount 1)
  obtain ⟨inputs, rows⟩ := count.writeInputs version limits selected size bound w.modeInputs
  have src := rows.outputSource version count bound
  obtain ⟨n, wrote⟩ := rows.writeOutputCount src regular (w.outputCount 0) (w.outputCount 1)
  obtain ⟨outputs, all⟩ := wrote.writeOutputs regular w.outputs
  obtain ⟨written, tail⟩ := all.trailer regular w.lockTime w.method
  have before := tail.serializer version count rows wrote all
  obtain ⟨r, digest⟩ :=
    tail.doubleHash regular (before.modeIV version.decision size bound) w.passes
  obtain ⟨y, ret, mem, _, ptr, _⟩ := digest.leave version.decision before
  have changes : DigestChanges d.mem y.mem := by rw [mem]; exact digest.frame.changes before
  obtain ⟨shorter, pub⟩ := changes.operandsAt version.decision ret bound shape
  let _ := Core.Legacy.caller tx i coin
  refine ⟨r, y, version, ⟨start, counted, inputs, n, outputs, written, count, rows, wrote, all,
    tail, digest⟩, ⟨version.decision, ret, changes, ?_, shorter, pub, ?_⟩, mem⟩
  · apply (version.decision.memory size bound).belowWriter _ size bound
    intro a k gap
    exact changes a k (gap.storeField 0 4944 (by decide)) (gap.storeField 5080 32 (by decide))
  rw [mem, ptr]
  exact digest.digest


end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
