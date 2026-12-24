import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputStart

/-!
  # Active RV64 output frame and receiver

  Both amount and payload calls may change every scratch byte
  below the output writer. The nested count preserves this same
  boundary. The caller keeps its script pointer, guard and link.

  Checked claims:
  * All permitted replies leave the outer frame intact.
  * The stream advances by the measured argument.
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


/-- The output writer retains its script object and receiver
between writes and until the checked epilogue. -/
structure OutputWork (entry : State) (p : Word) (bytes : List UInt8) (s : State) : Prop where
  /-- The local stack, object pointer and receiver remain in place. -/
  regs : s.regs 2 = outputFrame ∧ s.regs 8 = p ∧ s.regs 9 = context ∧ s.regs 18 = 0x6028
  /-- Registers carried through both the output and count calls are unchanged. -/
  held : CountHeld entry.regs s.regs
  /-- The guard and four registers are ready for the return block. -/
  saved : OutputSaved entry.regs s.mem
  /-- All writes stay below the signing frame or in the receiver. -/
  changes : Changes entry.mem s.mem
  /-- The receiver contains this exact prefix. -/
  stream : Core.Sha.Buffered s.mem context bytes

/-- Returning from either nested callee preserves the guard and
script pointer and leaves the receiver with the measured new prefix. -/
theorem OutputWork.advance {more : List UInt8} (h : OutputWork entry p bytes s)
    (kept : ParserKept s.regs t.regs) (changed : Changes s.mem t.mem outputFrame)
    (stream : Core.Sha.Buffered t.mem context more) : OutputWork entry p more t := by
  refine ⟨?_, ?_, h.saved.after changed,
    h.changes.trans (changed.outer (by decide)), stream⟩
  · unfold ParserKept at kept
    simpa (disch := decide) only [kept] using h.regs
  intro k hk
  refine (kept k ?_).trans (h.held k hk)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at *
  omega

/-- Every permitted SHA reply resumes at the linked call site
with the actual amount or script bytes appended. -/
theorem OutputWork.returned {chunk : List UInt8} {ret : Word} (h : OutputWork entry p bytes s)
    (request : Request bytes chunk ret s) (ok : Reply s t) :
    t.pc = ret ∧ OutputWork entry p (bytes ++ chunk) t := by
  obtain ⟨pc, _, kept, newStream⟩ := request.returned ok
  exact ⟨pc, h.advance kept (request.changes ok (by rw [h.regs.1])) newStream⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A frame-local amount or a disjoint output script meets the
SHA contract with the actual register length and argument bytes. -/
theorem OutputWork.request {chunk : List UInt8} {ret addr : Word}
    (h : OutputWork entry p bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64Sha256WriteBase) (link : s.regs 1 = ret)
    (accessLink : TextAccess permissions ret 2)
    (ctx : s.regs 10 = context) (ptr : s.regs 11 = addr)
    (len : (s.regs 12).toNat = chunk.length) (fits : bytes.length + chunk.length < 2 ^ 64)
    (area : Span permissions.readable addr chunk.length)
    (outside : DisjointRead context 104 addr chunk.length)
    (above : DisjointRead 0x7000 (outputFrame.toNat - 0x7000) addr chunk.length)
    (arg : ShaReply.argument s.mem addr (s.regs 12) = chunk) :
    Request bytes chunk ret s := by
  refine ⟨pc, writeText (h.changes.writes.image image) size, ⟨link, accessLink⟩, ctx,
    ⟨readable (by decide), writable (by decide) (by decide), by decide⟩, h.stream,
    ⟨len, fits⟩, ?_, ?_, ?_⟩
  · rw [ptr]
    exact ⟨area, arg⟩
  · rw [h.regs.1]
    exact ⟨by decide, by decide, readable (by decide), writable (by decide) (by decide)⟩
  rw [ptr, h.regs.1]
  exact ⟨outside, away (by decide), above⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
