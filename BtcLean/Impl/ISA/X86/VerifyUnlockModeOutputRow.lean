import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputReturn

/-!
  # A complete effective output

  The value, two possible CompactSize writes and payload use
  independent scratch. Every return supplies the next state.

  Checked claims:
  * The measured row extends the prefix exactly by the effective output.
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

/-- Each original or substituted row supplies its amount, length and
payload, followed by the guard, return and cursor increment. -/
def ModeOutputRow (method : UInt8) (body : TxBody) (i : Nat) (s out : State) (j : Nat)
    (bytes : List UInt8) (scratch : Fin 4 → Memory) : Prop :=
  ∃ (valid : j < body.outputs.val.length), ∃ amount length last back,
    let x := Core.Legacy.outputValue i j method.toUInt32 (body.outputs.val[j]'valid)
    ModeAmount method body i j bytes x s amount (scratch 0) ∧
    RowLength amount length x.scriptPubKey.code.val.length
      (bytes ++ Codec.encode x.value) (scratch 1) (scratch 2) ∧
    RowPayload length last (bytes ++ Codec.encode x.value ++
      CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length))
      x.scriptPubKey.code.val (scratch 3) ∧
    Returns permissions last (· = back) ∧
    back.pc = coreAMD64SignatureHashBase + rowResume (substitutes method i j) ∧
    CheckedTrace permissions back out

/-- An active row commits exactly the next effective output and
preserves all memory outside the existing reservation. -/
theorem ModeOutputPosition.write
    (h : ModeOutputPosition method body i coin hash signature size j s)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (active : j < Core.Legacy.outputCount body i method.toUInt32)
    (scratch : Fin 4 → Memory) :
    ∃ out, ModeOutputRow method body i s out j
        (modeOutputBytes method body i hash signature size j) scratch ∧
      Scan.Framed s.mem out.mem (scratchAt (countLink true)) 4944 ∧
      ModeOutputPosition method body i coin hash signature size (j + 1) out := by
  have valid := active.trans_le (Core.Legacy.outputCount_valid regular)
  let x := Core.Legacy.outputValue i j method.toUInt32 (body.outputs.val[j]'valid)
  let script := x.scriptPubKey.code.val
  have same : rowScriptBytes (substitutes method i j) (body.outputs.val[j]'valid) = script := by
    by_cases useBlank : isSingle method.toUInt32 ∧ j < i
    · simp only [substitutes, decide_eq_true useBlank, rowScriptBytes,
        script, x, Core.Legacy.outputValue, ite_eq_left useBlank]
      rfl
    simp [substitutes, rowScriptBytes, script, x, Core.Legacy.outputValue, useBlank]
  let bytes := modeOutputBytes method body i hash signature size j
  let amount := bytes ++ Codec.encode x.value
  let head := amount ++ CompactSize.encode (UInt64.ofNat script.length)
  have step : modeOutputBytes method body i hash signature size (j + 1) = head ++ script :=
    Core.Legacy.output_step regular _ active
  have fits : (head ++ script).length ≤ 2 ^ 24 := by
    rw [← step]
    exact Spend.SerializerOutputs.bound (i := i) (sig := signature) (method := method.toUInt32)
      h.live.source.limits size _
  have room : amount.length + 5 < 2 ^ 64 ∧ head.length + script.length < 2 ^ 64 := by
    simp only [head, List.length_append] at fits ⊢
    omega
  obtain ⟨value, a, atValue, frame, one⟩ := h.submit regular active (scratch 0)
  have sized := one.length atValue room.1 (scratch 1) (scratch 2)
  dsimp only at sized
  rw [same] at sized
  obtain ⟨length, b, atSize, g, two⟩ := sized
  have payload := two.payload atSize (by rw [same]; exact room.2) (scratch 3)
  dsimp only at payload
  rw [same] at payload
  obtain ⟨last, c, atEnd, k, three⟩ := payload
  obtain ⟨back, out, ret, link, next, mem, pos⟩ := three.advance atEnd regular active step.symm
  refine ⟨out, ⟨valid, value, length, last, back, a, b, c, ret, link, next⟩, ?_, pos⟩
  rw [mem]
  intro addr width gap
  exact ((frame.trans (g.trans k).outer).span _ _ gap).trans
    (rowHeap_local _ _ _ _ (gap.storeField 4728 40 (by decide)))


end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
