import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankCall

/-!
  # The RV64 all-ones amount through the linked output writer

  At a substituted position the caller supplies the all-ones
  amount in register 11. The existing prologue
  copies it to the writer frame prior to the actual SHA call.

  Checked claims:
  * The original output prologue establishes the signed amount request.
  * The eight bytes of that argument encode the blank amount.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : script.length ≤ 10000}
open BtcLean.Script.Sighash (blankOutput)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual all-ones register and local object reach the SHA
call with the full eight-byte unsigned blank amount. -/
theorem submitBlank
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee) (pc : s.pc = coreRV64OutputWriterBase)
    (top : s.regs 2 = hashFrame) (ctx : s.regs 10 = context)
    (amount : s.regs 11 = -1) (obj : s.regs 12 = hashFrame + 512)
    (stream : Core.Sha.Buffered s.mem context bytes) (fits : bytes.length + 8 < 2 ^ 64) :
    ∃ t, CheckedTrace permissions s t ∧ OutputWork s (hashFrame + 512) bytes t ∧
      Request bytes (Codec.encode blankOutput.value) (coreRV64OutputWriterBase + 42) t := by
  obtain ⟨mapped, ex⟩ := outputText image size
  obtain ⟨t, path, write, link, base, script, receiver, arg, addr, len, canary, held, mem⟩ :=
    outputStart mapped ex top ctx (image.field size rfl (by decide)) guard
  rw [← pc] at path
  have frame : Framed s.mem t.mem outputFrame 48 := by rw [mem]; exact outputSave_frame _ _
  obtain ⟨saved, copy⟩ := outputSave_words s.mem s.regs
  have live : OutputWork s (hashFrame + 512) bytes t :=
    ⟨⟨base, script.trans obj, receiver, canary⟩, held, by rw [mem]; exact saved,
      outputSave_changes frame, stream.after frame (away (by decide))⟩
  have width : (Codec.encode blankOutput.value).length = 8 := encodeBitVecLE_length _ _
  refine ⟨t, path, live, live.request image size write link
    ⟨by decide, ex.2.field 42 2 (by decide)⟩ arg addr ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [len, width]
    rfl
  · rw [width]
    exact fits
  · rw [width]
    exact readable (by decide)
  · rw [width]
    exact away (by decide)
  · rw [width]
    exact away (by decide)
  rw [len, mem]
  exact SerializerWord.read64 (copy.trans amount)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
