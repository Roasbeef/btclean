import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputSubmit

/-!
  # First effective output or lock time

  The signer's cursor retains the original count decision and the
  caller even when no output is submitted.

  Checked claims:
  * Every positive count supplies the first measured amount under all
    writer choices. Zero outputs skip the helper altogether.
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

/-- The measured count separates an immediate exit from a
nonempty sequence of effective outputs. -/
theorem reachModeAmount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let n := Core.Legacy.outputCount tx.body i method.toUInt32
    let bytes := modeOutputBytes method tx.body i hash sig.data size 0
    ModeOutputCountThrough method tx i input coin hash sig pub size (fun d _ ready =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      ∃ y, CheckedTrace permissions ready y ∧ y.mem = ready.mem ∧
        ModeOutputPosition method tx.body i coin hash sig.data size 0 y ∧
        (n = 0 → y.pc = coreAMD64SignatureHashBase + 981) ∧
        ∀ (_ : 0 < n) (scratch : Memory), ∃ x out,
          tx.body.outputs.val[0]? = some x ∧
          let row := Core.Legacy.outputValue i 0 method.toUInt32 x
          ModeAmount method tx.body i 0 bytes row y out scratch ∧
          out.pc = coreAMD64OutputWriterBase + 45 ∧
          ModeRowLive method (substitutes method i 0) tx.body i coin 0
            (bytes ++ Codec.encode row.value) out) := by
  intro n bytes
  apply reachModeOutputCount (Spend.TxLimits.of_weight weight member) selected seq pk size same
    good last regular
  intro ptr address array v u t d ctor back call scratch s start out first second
    choices finish one two ready prior count inputs written
  obtain ⟨y, run, mem, pos⟩ := written.position regular
  refine ⟨prior.decision.agrees weight member ordered selected spent seq pk size same good,
    y, run, mem, pos, ?_, ?_⟩
  · intro empty
    have exit := pos.place
    rw [ite_eq_left empty.symm] at exit
    exact exit
  intro active work
  obtain ⟨last, step, pc, _, live⟩ := pos.submit regular active work
  exact ⟨_, last, List.getElem?_eq_getElem (active.trans_le
    (Core.Legacy.outputCount_valid regular)), step, pc, live⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
