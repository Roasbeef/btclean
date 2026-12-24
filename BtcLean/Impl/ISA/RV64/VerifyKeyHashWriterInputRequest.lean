import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputPoint

/-!
  # The service boundary of the RV64 input loop

  Each linked Write call uses the signing stack pointer. Argument
  stores stay between the saved pointers and the SHA context.
  Private callee scratch lies entirely below these stores.

  Checked claims:
  * An argument store preserves the cursor and the current receiver.
  * Each measured slice admits a framed response at its actual link.
  * Every response advances the cursor's byte stream in order.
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
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize

variable {addr ret : Word} {chunk : List UInt8}

/-- A local store in the region below the receiver preserves the
signing metadata, saved caller and pending SHA state. -/
theorem InputCursor.localStore (h : InputCursor entry body i j bytes s)
    (regs : InputRegs entry.regs i j t.regs) (frame : Framed s.mem t.mem (hashFrame + 72) 536) :
    InputCursor entry body i j bytes t := by
  have change : InputChanges s.mem t.mem :=
    fun a k _ high => frame a k (by simpa using high.storeField 0 536 (by decide))
  exact ⟨regs, change.saved h.saved, change.fields h.slots, below_trans h.writes change.writes,
    h.stream.after frame (away (by decide))⟩

/-- The output-number copy is a local argument store within the
lower region of the signing frame. -/
theorem vout_frame (m : Memory) (j : Nat) :
    Framed m (wordCopy m (row j + 32) (hashFrame + 152)) (hashFrame + 72) 536 :=
  fun _ _ gap => (gap.storeField 80 4 (by decide)).read_store _ _

/-- The service reply returns to its actual link. Its private scratch,
volatile registers and receiver writes cannot affect the next input. -/
theorem InputCursor.returned (h : InputCursor entry body i j bytes s)
    (request : Request bytes chunk ret s) (reply : Reply s t) :
    t.pc = ret ∧ ParserKept s.regs t.regs ∧ InputCursor entry body i j (bytes ++ chunk) t := by
  obtain ⟨pc, _, kept, stream⟩ := request.returned reply
  have change := request.changes (limit := hashFrame) reply (by rw [h.regs.1])
  exact ⟨pc, kept, h.advance kept change.inputs stream⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The exact slice in a reached input call establishes the complete
service request, including stack, receiver, link and length. -/
theorem InputCursor.request (h : InputCursor entry body i j bytes t)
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
