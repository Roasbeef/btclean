import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeVout
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputRequest

/-!
  # RV64 input writes with the effective mode

  The input cursor needs the saved masks as well as the origin.
  Argument stores use a lower offset slot and an upper local range.

  Checked claims:
  * Both store footprints leave the upper caller and the SHA state intact.
  * The measured slice and existing service contract advance this same cursor.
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

variable {addr ret : Word} {chunk : List UInt8}

/-- A local store in the region below the receiver preserves the
signing metadata, saved caller and pending SHA state. -/
theorem Cursor.localStore (h : Cursor entry body i j method bytes s)
    (regs : InputRegs entry.regs i j t.regs) (frame : Framed s.mem t.mem (hashFrame + 72) 536) :
    Cursor entry body i j method bytes t := by
  have change : InputChanges s.mem t.mem :=
    fun a k _ high => frame a k (by simpa using high.storeField 0 536 (by decide))
  exact ⟨regs, change.saved h.saved, h.slots.after change, below_trans h.writes change.writes,
    h.stream.after frame (away (by decide))⟩

/-- Saving a row offset at the bottom of the frame leaves all
higher input slots and the SHA receiver unchanged. -/
theorem Cursor.offsetStore (h : Cursor entry body i j method bytes s)
    (regs : InputRegs entry.regs i j t.regs) (v : Word)
    (mem : t.mem = store64 s.mem hashFrame v) :
    Cursor entry body i j method bytes t := by
  have frame : Framed s.mem t.mem hashFrame 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  have change : InputChanges s.mem t.mem := by
    intro a n low _
    exact frame a n (low.storeField (hashFrame.toNat - 0x7000) 8 (by decide))
  exact ⟨regs, change.saved h.saved, h.slots.after change, below_trans h.writes change.writes,
    h.stream.after frame (away (by decide))⟩

/-- The service reply returns to its actual link. Its private scratch,
volatile registers and receiver writes cannot affect the next input. -/
theorem Cursor.returned (h : Cursor entry body i j method bytes s)
    (request : Request bytes chunk ret s) (reply : Reply s t) :
    t.pc = ret ∧ ParserKept s.regs t.regs ∧ Cursor entry body i j method (bytes ++ chunk) t := by
  obtain ⟨pc, _, kept, stream⟩ := request.returned reply
  have change := request.changes (limit := hashFrame) reply (by rw [h.regs.1])
  exact ⟨pc, kept, h.advance kept change.inputs stream⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The exact slice in a reached input call establishes the complete
service request, including stack, receiver, link and length. -/
theorem Cursor.request (h : Cursor entry body i j method bytes t)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : t.pc = coreRV64Sha256WriteBase) (link : t.regs 1 = ret)
    (accessLink : TextAccess permissions ret 2)
    (ctx : t.regs 10 = context) (ptr : t.regs 11 = addr)
    (len : (t.regs 12).toNat = chunk.length) (fits : bytes.length + chunk.length < 2 ^ 64)
    (slice : Slice addr chunk.length)
    (arg : ShaReply.argument t.mem addr (t.regs 12) = chunk) :
    Request bytes chunk ret t := by
  refine ⟨pc, writeText (h.writes.image image) size, ⟨link, accessLink⟩, ctx,
    ⟨readable (by decide), writable (by decide) (by decide), by decide⟩, h.stream,
    ⟨len, fits⟩, ?_, ?_, ?_⟩
  · rw [ptr]
    exact ⟨slice.1, arg⟩
  · rw [h.regs.1]
    exact ⟨by decide, by decide, readable (by decide), writable (by decide) (by decide)⟩
  rw [ptr, h.regs.1]
  exact ⟨slice.2.1, away (by decide), slice.2.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
