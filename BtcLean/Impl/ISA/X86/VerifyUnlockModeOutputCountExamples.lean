import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputCountWitness
import BtcLean.Impl.ISA.Spend.LegacyHashPresent

/-!
  # Two ordinary output-count continuations

  The first transaction has one physical output. The second has four,
  including an output after the selected position.

  Checked claims:
  * NONE returns to +981 with its zero count.
  * SINGLE returns to +1929 with R12 equal to three.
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

private theorem throughCount {m : UInt8} (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle m.toUInt32 ∧ body.outputs.val.length ≤ i))
    (size : hash.length = 20) (different : signature ≠ hash) :
    (modeOutputBytes m body i hash signature size 0).length =
      (inputPrefix body m.toUInt32).length + 41 * inputCount body m.toUInt32 + 25 +
        (CompactSize.encode (UInt64.ofNat (Core.Legacy.outputCount body i m.toUInt32))).length := by
  have len := Core.Legacy.record_length (sig := signature) (method := m.toUInt32)
    valid size le_rfl
  dsimp only at len
  rw [ite_eq_left (selectedInput_valid valid m.toUInt32), Spend.keyHashCode_length size,
    ite_eq_right different] at len
  rw [modeOutputBytes, Core.Legacy.output_start valid regular, List.length_append, len]

/-- The NONE fixture writes zero and resumes directly at lock time. -/
theorem noneOutputCount (version count extra : Memory)
    (work : Nat → Fin 5 → Memory) (one two : Memory) :
    let f := noOutputs
    ∃ ptr address array v u t d ctor saved call s start counted out ready,
      ModeWritten 2 f.tx 2 f.coin f.hash f.signature.data f.key.data
        ptr address array v u t d ctor saved call version s ∧
      ModeCountWritten 2 f.tx 2 f.hash f.signature.data s start counted count extra ∧
      ModeInputsWritten 2 f.tx.body 2 f.coin f.hash f.signature.data f.size work counted out ∧
      ModeOutputCount 2 f.tx.body 2 f.coin f.hash f.signature.data f.size out ready one two ∧
      ready.pc = coreAMD64SignatureHashBase + 981 ∧
      readLE ready.mem (writerContext + 96) 8 = 154 ∧
      Core.Sha.Buffered ready.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode f.hash f.signature.data)
          f.tx.body 2 2).take 154) := by
  intro f
  obtain ⟨b, weight, member⟩ := noOutputs_fields.1
  let coins := [f.coin, f.coin, f.coin]
  have ordered : coins.length = f.tx.body.inputs.val.length := rfl
  have last : f.signature.data.getLast? = some 2 := rfl
  obtain ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, out,
    ready, prior, request, inputs, written, _, pc, n, stream⟩ :=
    existsModeOutputCount_of_weight weight member ordered f.selected (by rfl)
      f.seq f.pk f.size f.same f.good last
      (fun h => (by decide : ¬isSingle (2 : UInt8).toUInt32) h.1)
      version count extra work one two
  have len : (modeOutputBytes 2 f.tx.body 2 f.hash f.signature.data f.size 0).length = 154 := by
    have different : f.signature.data ≠ f.hash := fun eq => by
      have sz := f.size
      rw [← eq, show f.signature.data = [2] from noOutputs_fields.2.1] at sz
      contradiction
    rw [throughCount (by decide) (by decide) f.size different]
    rfl
  rw [len] at n stream
  exact ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, out, ready,
    prior, request, inputs, written, pc, n, stream⟩

/-- The selected position two gives a count of three even with a
fourth output in the transaction. -/
theorem presentOutputCount (version count extra : Memory)
    (work : Nat → Fin 5 → Memory) (one two : Memory) :
    let f := presentSource
    ∃ ptr address array v u t d ctor saved call s start counted out ready,
      ModeWritten 3 present 2 f.coin f.hash f.signature.data f.key.data
        ptr address array v u t d ctor saved call version s ∧
      ModeCountWritten 3 present 2 f.hash f.signature.data s start counted count extra ∧
      ModeInputsWritten 3 present.body 2 f.coin f.hash f.signature.data f.size work counted out ∧
      ModeOutputCount 3 present.body 2 f.coin f.hash f.signature.data f.size out ready one two ∧
      ready.pc = coreAMD64SignatureHashBase + 1929 ∧ ready.regs 12 = 3 ∧
      readLE ready.mem (writerContext + 96) 8 = 154 ∧
      Core.Sha.Buffered ready.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode f.hash f.signature.data)
          present.body 2 3).take 154) := by
  intro f
  obtain ⟨⟨b, weight, member⟩, selected, _, rows, outputs, _⟩ := present_fields
  let coins := [f.coin, f.coin, f.coin]
  have ordered : coins.length = present.body.inputs.val.length := rows.symm
  have last : f.signature.data.getLast? = some 3 := rfl
  obtain ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, out,
    ready, prior, request, inputs, written, _, pc, n, stream⟩ :=
    existsModeOutputCount_of_weight weight member ordered selected (by rfl)
      f.seq f.pk f.size f.same f.good last
      (fun h => (by omega : ¬present.body.outputs.val.length ≤ 2) h.2)
      version count extra work one two
  have len : (modeOutputBytes 3 present.body 2 f.hash f.signature.data f.size 0).length = 154 := by
    have different : f.signature.data ≠ f.hash := fun eq => by
      have sz := f.size
      rw [← eq, show f.signature.data = [3] from present_fields.2.2.1] at sz
      contradiction
    rw [throughCount (by decide) (by decide) f.size different]
    rfl
  rw [len] at n stream
  exact ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, out, ready,
    prior, request, inputs, written, pc, written.live.regs.2.2.2.1 (by decide), n, stream⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
