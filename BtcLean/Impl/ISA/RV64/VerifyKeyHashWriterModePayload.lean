import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeCount
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptPayload

/-!
  # The selected script payload reaches the RV64 writer

  At the exhausted second pass, the live pointer difference gives
  the byte count. The original selected offset survives the payload
  write until the following sequence load.

  Checked claims:
  * The entire measured script extends the signing prefix.
  * Every admitted response reaches +656 with the original offset.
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
  {base : Word}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos : Nat} {second : Bool}

/-- The next sequence load uses the original selected input. -/
def AtSelectedSequence (entry : State) (body : TxBody) (i j : Nat) (method : UInt8)
    (bytes : List UInt8) (s : State) : Prop :=
  s.pc = coreRV64SignatureHashBase + 656 ∧ readLE s.mem hashFrame 8 = word (104 * i) ∧
    Cursor entry body i j method bytes s

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The second pass gives the actual script payload to SHA and
returns to the sequence lookup for the original selected row. -/
theorem ReaderDone.write (h : ReaderDone base entry body i j method bytes code true s)
    (source : ScriptSource script code base entry) (fits : bytes.length + code.length < 2 ^ 64) :
    PayloadThrough bytes code s (AtSelectedSequence entry body i j method (bytes ++ code)) := by
  obtain ⟨pc, iter, live⟩ := h
  obtain ⟨mapped, ex⟩ := (live.live.writes.image source.image).signatureHash source.size
  obtain ⟨len, contents⟩ := source.ready live.live.writes (Nat.zero_le _)
  rw [List.drop_zero] at contents
  obtain ⟨call, run, target, link, ctx, addr, count, regs, mem⟩ :=
    scanWriteAt mapped ex live.live.regs live.regs len source.pos iter
  rw [← pc] at run
  have cursor : Cursor entry body i j method bytes call :=
    ⟨regs, by rw [mem]; exact live.live.saved, by rw [mem]; exact live.live.slots,
      by rw [mem]; exact live.live.writes, by rw [mem]; exact live.live.stream⟩
  have request : Request bytes code (coreRV64SignatureHashBase + 548) call := by
    refine cursor.request source.image source.size target link
      ⟨by decide, ex.2.field 548 2 (by decide)⟩ ctx addr ?_ fits (scanSlice source.held.1) ?_
    · rw [count]
      exact Nat.mod_eq_of_lt (by omega)
    rw [mem]
    exact ShaReply.reads count (by omega) contents.contents
  refine ⟨call, run, request, ?_⟩
  intro back reply
  obtain ⟨site, _, after⟩ := cursor.returned request reply
  have slot : readLE back.mem hashFrame 8 = word (104 * i) := by
    rw [request.keeps reply (by rw [regs.1]; exact away (by decide)) (away (by decide)), mem]
    exact live.slot
  have loaded := ((after.writes.image source.image).signatureHash source.size).1
  obtain ⟨out, jump, dest, held, same⟩ := scanReturnAt loaded ex after.regs
  rw [← site] at jump
  exact ⟨out, jump, dest, by rw [same]; exact slot, held, by rw [same]; exact after.saved,
    by rw [same]; exact after.slots, by rw [same]; exact after.writes,
    by rw [same]; exact after.stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
