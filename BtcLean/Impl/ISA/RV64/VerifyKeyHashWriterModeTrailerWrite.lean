import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeTrailerCall

/-!
  # Both final writes advance the same measured receiver

  The two four-byte arguments use disjoint stack positions.
  Their appends preserve the transaction, register saves and
  original complete method.

  Checked claims:
  * Every admitted writer response appends the supplied field and returns to its link.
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
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}
variable {addr ret : Word} {chunk : List UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A checked four-byte call uses a readable disjoint local and the
receiver for this prefix. Its reply returns to the actual link. -/
theorem Sending.trailer (h : Sending entry body i method bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (path : CheckedArrives permissions s (TrailerCall s.regs ret addr heap))
    (link : TextAccess permissions ret 2)
    (frame : Framed s.mem heap (hashFrame + 72) 536)
    (slice : Slice addr 4) (arg : ShaReply.argument heap addr 4 = chunk)
    (width : chunk.length = 4) (fits : bytes.length + 4 < 2 ^ 64) :
    WriteThrough bytes chunk ret s fun out =>
      out.pc = ret ∧ Sending entry body i method (bytes ++ chunk) out := by
  obtain ⟨call, run, pc, saved, ctx, ptr, len, kept, mem⟩ := path
  have copied : Framed s.mem call.mem (hashFrame + 72) 536 := by rw [mem]; exact frame
  have changes : InputChanges s.mem call.mem :=
    fun a k _ high => copied a k (by simpa using high.storeField 0 536 (by decide))
  have live := h.advance kept changes (h.stream.after copied (away (by decide)))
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
  refine ⟨call, run, request, fun _ reply => ?_⟩
  obtain ⟨pc, _, saved, stream⟩ := request.returned reply
  exact ⟨pc, live.advance saved (request.changes reply (by rw [live.base.1])).inputs stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
