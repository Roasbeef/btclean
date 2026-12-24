import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputWork
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputLoop

/-!
  # The amount received by RV64 Core's output writer

  The caller reads the original amount at the active 40-byte
  record. The output helper copies that register into its new
  frame and requests the bytes from there.

  Checked claims:
  * The first SHA argument is the original little-endian amount.
  * The response preserves the object pointer and guard.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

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
variable {body : TxBody} {i j : Nat} {bytes script : List UInt8}
  {entry : State} {p : Word} {x : TxOut}
open BtcLean.Serialize


variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked output prologue submits the exact copied amount.
The request retains the caller cursor and script pointer. -/
theorem submitAmount {ptr : Word}
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee) (pc : s.pc = coreRV64OutputWriterBase)
    (top : s.regs 2 = hashFrame) (ctx : s.regs 10 = context)
    (amount : s.regs 11 = readLE s.mem (outputRow j) 8) (obj : s.regs 12 = outputRow j + 8)
    (row : Core.Legacy.OutputAt s.mem (outputRow j) ptr x)
    (stream : Core.Sha.Buffered s.mem context bytes) (fits : bytes.length + 8 < 2 ^ 64) :
    ∃ t, CheckedTrace permissions s t ∧ OutputWork s (outputRow j + 8) bytes t ∧
      Request bytes (Codec.encode x.value) (coreRV64OutputWriterBase + 42) t := by
  obtain ⟨mapped, ex⟩ := outputText image size
  obtain ⟨t, path, write, link, base, script, receiver, arg, addr, len, canary, held, mem⟩ :=
    outputStart mapped ex top ctx (image.field size rfl (by decide)) guard
  rw [← pc] at path
  have frame : Framed s.mem t.mem outputFrame 48 := by rw [mem]; exact outputSave_frame _ _
  obtain ⟨saved, copy⟩ := outputSave_words s.mem s.regs
  have live : OutputWork s (outputRow j + 8) bytes t :=
    ⟨⟨base, script.trans obj, receiver, canary⟩, held, by rw [mem]; exact saved,
      outputSave_changes frame, stream.after frame (away (by decide))⟩
  have width : (Codec.encode x.value).length = 8 := encodeBitVecLE_length _ _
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
  exact row.amount_copy (copy.trans amount)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
