import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterTrailerCalls

/-!
  # Measuring four-byte RV64 signing arguments

  Both local stores stay below the receiver and above the saved
  method. The service can then replace its own private scratch and
  the receiver while the caller retains all saved values.

  Checked claims:
  * A trailer store preserves the receiver, guard and saved arguments.
  * The actual local bytes form a valid Write request.
  * Every response advances the same signing stream at the saved link.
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

open BtcLean.Serialize
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}

variable {P Q : State → Prop} {n : Nat} {size : script.length ≤ 10000}
variable {addr ret : Word} {chunk : List UInt8}


/-- A local store below the receiver preserves the caller's saved
arguments and all signing bytes produced by the output loop. -/
theorem OutputLive.localStore (h : OutputLive entry body bytes s)
    (kept : ParserKept s.regs t.regs) (frame : Framed s.mem t.mem (hashFrame + 72) 536) :
    OutputLive entry body bytes t := by
  have change : InputChanges s.mem t.mem :=
    fun a k _ high => frame a k (by simpa using high.storeField 0 536 (by decide))
  unfold ParserKept at kept
  refine ⟨?_, ?_, ?_, change.saved h.saved, below_trans h.writes change.writes,
    h.stream.after frame (away (by decide))⟩
  · simpa (disch := decide) only [kept] using h.base
  · simpa (disch := decide) only [kept] using h.args
  rw [frame _ _ (away (by decide))]
  exact h.mode

/-- Returning from a measured trailer request appends exactly that
field while retaining the caller and its original transaction. -/
theorem OutputLive.returned (h : OutputLive entry body bytes s)
    (request : Request bytes chunk ret s) (reply : Reply s t) :
    t.pc = ret ∧ OutputLive entry body (bytes ++ chunk) t := by
  obtain ⟨pc, _, kept, stream⟩ := request.returned reply
  exact ⟨pc, h.advance kept (request.changes reply (by rw [h.base.1])) stream⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A checked four-byte call uses a readable disjoint local and the
receiver for this prefix. Its reply returns to the actual link. -/
theorem OutputLive.trailer (h : OutputLive entry body bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (path : CheckedArrives permissions s (TrailerCall s.regs ret addr heap))
    (link : TextAccess permissions ret 2)
    (frame : Framed s.mem heap (hashFrame + 72) 536)
    (slice : Slice addr 4) (arg : ShaReply.argument heap addr 4 = chunk)
    (width : chunk.length = 4) (fits : bytes.length + 4 < 2 ^ 64) :
    WriteThrough bytes chunk ret s fun out =>
      out.pc = ret ∧ OutputLive entry body (bytes ++ chunk) out := by
  obtain ⟨call, run, pc, saved, ctx, ptr, len, kept, mem⟩ := path
  have live : OutputLive entry body bytes call := h.localStore kept (by rw [mem]; exact frame)
  have request : Request bytes chunk ret call := by
    refine ⟨pc, writeText (live.writes.image image) size, ⟨saved, link⟩, ctx,
      ⟨readable (by decide), writable (by decide) (by decide), by decide⟩, live.stream,
      ⟨by rw [len, width]; rfl, by rw [width]; exact fits⟩, ?_, ?_, ?_⟩
    · rw [ptr, len, mem, width]
      exact ⟨slice.1, arg⟩
    · rw [live.base.1]
      exact ⟨by decide, by decide, readable (by decide), writable (by decide) (by decide)⟩
    rw [ptr, live.base.1, width]
    exact ⟨slice.2.1, away (by decide), slice.2.2⟩
  exact ⟨call, run, request, fun _ reply => live.returned request reply⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
