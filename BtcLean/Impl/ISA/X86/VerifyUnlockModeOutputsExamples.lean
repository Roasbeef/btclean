import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputsWitness
import BtcLean.Impl.ISA.Spend.LegacyHashPresent

/-!
  # Two complete output loops

  The first transaction has one physical output. The second has four,
  including an output after the selected position.

  Checked claims:
  * NONE reaches +981 with 154 bytes.
  * SINGLE substitutes two blanks and reaches +981 with 182 bytes.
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

open Spend.LegacyHashExample

/-- The selected NONE input omits the original output and reaches lock
time with the measured zero count. -/
theorem noneOutputs (version count extra : Memory)
    (work : Nat → Fin 5 → Memory) (one two : Memory) (slots : Nat → Fin 4 → Memory) :
    let f := noOutputs
    ∃ ptr address array v u t d ctor saved call s start counted out ready endRows,
      ModeWritten 2 f.tx 2 f.coin f.hash f.signature.data f.key.data
        ptr address array v u t d ctor saved call version s ∧
      ModeCountWritten 2 f.tx 2 f.hash f.signature.data s start counted count extra ∧
      ModeInputsWritten 2 f.tx.body 2 f.coin f.hash f.signature.data f.size work counted out ∧
      ModeOutputCount 2 f.tx.body 2 f.coin f.hash f.signature.data f.size out ready one two ∧
      ModeOutputsWritten 2 f.tx.body 2 f.coin f.hash f.signature.data f.size slots ready
        endRows ∧
      endRows.pc = coreAMD64SignatureHashBase + 981 ∧
      readLE endRows.mem (writerContext + 96) 8 = 154 ∧
      Core.Sha.Buffered endRows.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode f.hash f.signature.data)
          f.tx.body 2 2).take 154) := by
  intro f
  obtain ⟨b, weight, member⟩ := noOutputs_fields.1
  let coins := [f.coin, f.coin, f.coin]
  have ordered : coins.length = f.tx.body.inputs.val.length := rfl
  have last : f.signature.data.getLast? = some 2 := rfl
  have regular : ¬(isSingle (2 : UInt8).toUInt32 ∧ f.tx.body.outputs.val.length ≤ 2) :=
    (fun h => (by decide : ¬isSingle (2 : UInt8).toUInt32) h.1)
  obtain ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, out,
    ready, endRows, prior, request, inputs, written, done, _, pc, n, stream⟩ :=
    existsModeOutputs_of_weight weight member ordered f.selected (by rfl)
      f.seq f.pk f.size f.same f.good last regular
      version count extra work one two slots
  have len : (modeOutputBytes 2 f.tx.body 2 f.hash f.signature.data f.size
      (Core.Legacy.outputCount f.tx.body 2 2)).length = 154 := by
    have eq := congrArg List.length
      (Core.Legacy.output_complete (sig := f.signature.data) done.live.source.valid regular f.size)
    have eq := eq.trans noOutputs_message.2.1
    rw [List.length_append, List.length_append] at eq
    change (modeOutputBytes 2 f.tx.body 2 f.hash f.signature.data f.size
      (Core.Legacy.outputCount f.tx.body 2 2)).length + 4 + 4 = 162 at eq
    omega
  erw [len] at n stream
  exact ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, out, ready,
    endRows, prior, request, inputs, written, done, pc, n, stream⟩

/-- The selected third input reaches lock time after two blanks and
its own output, excluding the fourth row. -/
theorem presentOutputs (version count extra : Memory)
    (work : Nat → Fin 5 → Memory) (one two : Memory) (slots : Nat → Fin 4 → Memory) :
    let f := presentSource
    ∃ ptr address array v u t d ctor saved call s start counted out ready endRows,
      ModeWritten 3 present 2 f.coin f.hash f.signature.data f.key.data
        ptr address array v u t d ctor saved call version s ∧
      ModeCountWritten 3 present 2 f.hash f.signature.data s start counted count extra ∧
      ModeInputsWritten 3 present.body 2 f.coin f.hash f.signature.data f.size work counted out ∧
      ModeOutputCount 3 present.body 2 f.coin f.hash f.signature.data f.size out ready one two ∧
      ModeOutputsWritten 3 present.body 2 f.coin f.hash f.signature.data f.size slots ready
        endRows ∧
      endRows.pc = coreAMD64SignatureHashBase + 981 ∧
      readLE endRows.mem (writerContext + 96) 8 = 182 ∧
      Core.Sha.Buffered endRows.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode f.hash f.signature.data)
          present.body 2 3).take 182) := by
  intro f
  obtain ⟨⟨b, weight, member⟩, selected, _, rows, outputs, _⟩ := present_fields
  let coins := [f.coin, f.coin, f.coin]
  have ordered : coins.length = present.body.inputs.val.length := rows.symm
  have last : f.signature.data.getLast? = some 3 := rfl
  have regular : ¬(isSingle (3 : UInt8).toUInt32 ∧ present.body.outputs.val.length ≤ 2) :=
    (fun h => (by omega : ¬present.body.outputs.val.length ≤ 2) h.2)
  obtain ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, out,
    ready, endRows, prior, request, inputs, written, done, _, pc, n, stream⟩ :=
    existsModeOutputs_of_weight weight member ordered selected (by rfl)
      f.seq f.pk f.size f.same f.good last regular
      version count extra work one two slots
  have len : (modeOutputBytes 3 present.body 2 f.hash f.signature.data f.size
      (Core.Legacy.outputCount present.body 2 3)).length = 182 := by
    have eq := congrArg List.length
      (Core.Legacy.output_complete (sig := f.signature.data) done.live.source.valid regular f.size)
    have eq := eq.trans present_message.1
    rw [List.length_append, List.length_append] at eq
    change (modeOutputBytes 3 present.body 2 f.hash f.signature.data f.size
      (Core.Legacy.outputCount present.body 2 3)).length + 4 + 4 = 190 at eq
    omega
  erw [len] at n stream
  exact ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, out, ready,
    endRows, prior, request, inputs, written, done, pc, n, stream⟩


end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
