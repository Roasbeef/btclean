import BtcLean.Impl.ISA.X86.VerifyUnlockModeInputsReach
import BtcLean.Impl.ISA.X86.VerifyUnlockModeCountWitness
import BtcLean.Impl.ISA.Spend.LegacyHashNone

/-!
  # Measured input vector witnesses

  The witness keeps each reached state together with the same caller
  and each initial writer choice.

  Checked claims:
  * Every regular caller reaches the complete effective input prefix.
  * Method two reaches 153 bytes through all three original input positions.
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


/-- The current caller and all measured states can be recovered
for arbitrary fixed choices of private writer memory. -/
theorem ModeInputsThrough.witness {next : State → State → State → State → Prop}
    {size : hash.length = 20}
    (run : ModeInputsThrough method tx i input coin hash sig pub size next)
    (scratch first second : Memory) (work : Nat → Fin 5 → Memory) :
    ∃ ptr address array v u t d ctor back call s start out finish,
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s ∧
      ModeCountWritten method tx i hash sig.data s start out first second ∧
      ModeInputsWritten method tx.body i coin hash sig.data size work out finish ∧
      next d s out finish := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, prior,
      count, send⟩ := ModeCountThrough.witness run scratch first second
  obtain ⟨finish, inputs, result⟩ := send work
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, finish, prior,
    count, inputs, result⟩

open Spend.LegacyHashExample

/-- The third input with method two reaches the output branch
with exactly 153 bytes, including both cleared sequence words. -/
theorem noneInputs (version count extra : Memory) (work : Nat → Fin 5 → Memory) :
    ∃ ptr address array v u t d ctor saved call s start counted out,
      let code := Spend.keyHashCode noOutputs.hash noOutputs.signature.data
      let pre := Script.Sighash.legacyPreimage code noOutputs.tx.body 2 2
      ModeWritten 2 noOutputs.tx 2 noOutputs.coin noOutputs.hash noOutputs.signature.data
        noOutputs.key.data ptr address array v u t d ctor saved call version s ∧
      ModeCountWritten 2 noOutputs.tx 2 noOutputs.hash noOutputs.signature.data
        s start counted count extra ∧
      ModeInputsWritten 2 noOutputs.tx.body 2 noOutputs.coin noOutputs.hash
        noOutputs.signature.data noOutputs.size work counted out ∧
      out.pc = coreAMD64SignatureHashBase + 960 ∧ out.regs 14 = 3 ∧
      readLE out.mem (writerContext + 96) 8 = 153 ∧
      Core.Sha.Buffered out.mem writerContext (pre.take 153) := by
  obtain ⟨b, weight, member⟩ := noOutputs_fields.1
  let coins := [noOutputs.coin, noOutputs.coin, noOutputs.coin]
  have ordered : coins.length = noOutputs.tx.body.inputs.val.length := rfl
  have last : noOutputs.signature.data.getLast? = some 2 := rfl
  have run := reachModeInputs_of_weight weight member ordered noOutputs.selected (by rfl)
    noOutputs.seq noOutputs.pk noOutputs.size noOutputs.same noOutputs.good last
    (fun h => (by decide : ¬isSingle (2 : UInt8).toUInt32) h.1)
  obtain ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, out, prior,
    request, inputs, _, pc, index, n, stream⟩ := run.witness version count extra work
  have different : noOutputs.signature.data ≠ noOutputs.hash := fun eq => by
    have len := noOutputs.size
    rw [← eq, noOutputs_fields.2.1] at len
    contradiction
  have size : (Spend.keyHashCode noOutputs.hash noOutputs.signature.data).length = 25 := by
    rw [Spend.keyHashCode_length noOutputs.size, ite_eq_right different]
  rw [size] at n stream
  exact ⟨ptr, address, array, v, u, t, d, ctor, saved, call, s, start, counted, out,
    prior, request, inputs, pc, index, n, stream⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
