import BtcLean.Impl.ISA.X86.VerifyUnlockModeMessageWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputsExamples
import BtcLean.Impl.ISA.X86.VerifyUnlockModeIsolatedExample

/-!
  # Three linked messages before Finalize

  The observed SHA count and bytes cover input isolation, sequence
  clearing, blank substitution and the full method value.

  Checked claims:
  * All three reach lock time and then the checked Finalize setup.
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
open private sampleAll from BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-- The same selected input gives the exact measured bytes and count
under every assignment of writer scratch, and at least one such return. -/
def ModeMessageExample (tx : Tx) (f : Fixture) (method : UInt8) (n : Nat) : Prop :=
  let bytes := Script.Sighash.legacyPreimage (Spend.keyHashCode f.hash f.signature.data)
    tx.body 2 method.toUInt32
  let sent := fun s : State => s.pc = coreAMD64SignatureHashBase + 1045 ∧
    readLE s.mem (writerContext + 96) 8 = word n ∧ Core.Sha.Buffered s.mem writerContext bytes
  ModeMessageThrough method tx 2 f.input f.coin f.hash f.signature f.key f.size
      (fun _ _ s => sent s) ∧
    ∃ y s lock tag, ModeTrailerWritten method tx.body 2 f.coin f.hash f.signature.data
      f.size y s lock tag ∧ sent s

/-- A measured example with a known preimage length reaches that
count through the same weight-bounded caller in the two claims. -/
theorem modeMessageExample {f : Fixture}
    (weight : ∃ b : BtcLean.Block, b.WeightWithinLimit ∧ tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[2]? = some f.input)
    (last : f.signature.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ 2))
    (len : (Script.Sighash.legacyPreimage (Spend.keyHashCode f.hash f.signature.data)
      tx.body 2 method.toUInt32).length = n) :
    ModeMessageExample tx f method n := by
  obtain ⟨_, good, member⟩ := weight
  unfold ModeMessageExample
  intro bytes sent
  have run : ModeMessageThrough method tx 2 f.input f.coin f.hash f.signature f.key f.size
      (fun _ _ s => sent s) := by
    apply reachModeMessage (Spend.TxLimits.of_weight good member) selected f.seq f.pk f.size
      f.same f.good last regular
    intro ptr address array v u t d ctor back call scratch s start out first second
      choices finish one two ready rows endRows lock tag message
      version count inputs outputCount outputs written
    exact ⟨written.pc, len ▸ written.stream.count, written.stream⟩
  let z : Memory := fun _ => 0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, endRows, message, _, _, _, _, _,
      trailer, ok⟩ :=
    run.witness z z z (fun _ _ => z) z z (fun _ _ => z) z z
  exact ⟨run, endRows, message, z, z, trailer, ok⟩

/-- The NONE and present SINGLE fixtures yield 162 and 190 bytes.
ALL with input isolation yields 90 bytes including the full tag. -/
theorem modeMessages :
    ModeMessageExample noOutputs.tx noOutputs 2 162 ∧
    ModeMessageExample present presentSource 3 190 ∧
    ModeMessageExample bulk.tx bulk 0x81 90 := by
  obtain ⟨weight, selected, sig, _, outs, _⟩ := present_fields
  have regular : ¬(isSingle (0x81 : UInt8).toUInt32 ∧ bulk.tx.body.outputs.val.length ≤ 2) :=
    fun h => bulk_fields.2.2.2.2 h.1
  refine ⟨modeMessageExample noOutputs_fields.1 noOutputs.selected rfl
      (fun h => (by decide : ¬isSingle (2 : UInt8).toUInt32) h.1) noOutputs_message.2.1,
    modeMessageExample weight selected (by rw [sig]; rfl)
      (fun h => (by omega : ¬present.body.outputs.val.length ≤ 2) h.2) present_message.1,
    modeMessageExample ⟨sampleAll bulk, by decide +kernel, .head _⟩ bulk.selected
      bulk_fields.2.1 regular ?_⟩
  have valid := (List.getElem?_eq_some_iff.mp bulk.selected).choose
  have ne : bulk.signature.data ≠ bulk.hash := fun eq => by
    have n := bulk_fields.1
    rw [eq, bulk.size] at n
    contradiction
  have before := Core.Legacy.record_length (method := (0x81 : UInt8).toUInt32)
    (sig := bulk.signature.data) valid bulk.size le_rfl
  dsimp only at before
  rw [ite_eq_left (selectedInput_valid valid _), Spend.keyHashCode_length bulk.size,
    ite_eq_right ne] at before
  have done := Core.Legacy.output_complete (sig := bulk.signature.data) valid regular bulk.size
  dsimp only at done
  have active : 0 < Core.Legacy.outputCount bulk.tx.body 2 (0x81 : UInt8).toUInt32 := by decide
  have step := Core.Legacy.output_step regular
    (Spend.LegacyInputs.keyHashScript bulk.hash bulk.signature.data bulk.size) active
  dsimp only at step
  rw [Core.Legacy.output_original (method := (0x81 : UInt8).toUInt32) _
    (fun h => bulk_fields.2.2.2.2 h.1)] at step
  rw [← done, show Core.Legacy.outputCount bulk.tx.body 2 (0x81 : UInt8).toUInt32 = 0 + 1 from rfl,
    step, Core.Legacy.output_start valid regular]
  simp only [List.length_append, before]
  rfl


end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
