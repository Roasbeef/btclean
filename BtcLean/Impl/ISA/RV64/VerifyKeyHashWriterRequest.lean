import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInit

/-!
  # Measured SHA-256 writes during RV64 transaction signing

  Each request supplies the receiver, source and byte count from
  the actual linked call. The same contract handles the caller's
  local words and the transaction records.

  Checked claims:
  * The linked SHA-256 entry and the saved return halfword are executable.
  * The source, 104-byte receiver and private callee area are disjoint.
  * The cumulative byte count fits the receiver.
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

/-- A call measures the input bytes and the receiver independently
of the result returned by the SHA-256 service. -/
structure Request (before chunk : List UInt8) (ret : Word) (s : State) : Prop where
  /-- The invocation points to the linked SHA-256 Write method. -/
  target : s.pc = coreRV64Sha256WriteBase
  /-- Every instruction byte of the entry is loaded and executable. -/
  text : Text.Mapped coreRV64Sha256WriteBase coreRV64Sha256Write s.mem ∧
    TextAccess permissions coreRV64Sha256WriteBase coreRV64Sha256Write.size
  /-- The return address lies in the linked caller. -/
  link : s.regs 1 = ret ∧ TextAccess permissions ret 2
  /-- The first argument is the signing context. -/
  ctx : s.regs 10 = context
  /-- Both reads and writes are possible throughout the context. -/
  access : Span permissions.readable context 104 ∧ Span permissions.writable context 104 ∧
    context.toNat % 8 = 0
  /-- The context still represents the complete message before the call. -/
  prior : Core.Sha.Buffered s.mem context before
  /-- The third argument gives the exact length and the new total fits. -/
  count : (s.regs 12).toNat = chunk.length ∧ before.length + chunk.length < 2 ^ 64
  /-- The second argument supplies precisely these bytes. -/
  input : Span permissions.readable (s.regs 11) chunk.length ∧
    ShaReply.argument s.mem (s.regs 11) (s.regs 12) = chunk
  /-- The stack is aligned with a private area up to the active stack pointer. -/
  stack : (s.regs 2).toNat % 16 = 0 ∧ 0x7000 ≤ (s.regs 2).toNat ∧
    Span permissions.readable 0x7000 ((s.regs 2).toNat - 0x7000) ∧
    Span permissions.writable 0x7000 ((s.regs 2).toNat - 0x7000)
  /-- Scratch and receiver writes leave the input alone and cannot overlap each other. -/
  apart : DisjointRead context 104 (s.regs 11) chunk.length ∧
    DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) context 104 ∧
    DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) (s.regs 11) chunk.length

variable [supplied : Core.CallerMemory (BitVec 64)] {script : List UInt8}

/-- The retained image supplies both the write symbol and its execute permission. -/
theorem writeText (image : ScriptImage script m) (size : script.length ≤ 10000) :
    Text.Mapped coreRV64Sha256WriteBase coreRV64Sha256Write m ∧
      TextAccess permissions coreRV64Sha256WriteBase coreRV64Sha256Write.size :=
  ⟨image.mapped size (imageIndex coreRV64Sha256WriteBase) rfl (by decide +kernel),
    executable .sha256Write (by decide +kernel)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
