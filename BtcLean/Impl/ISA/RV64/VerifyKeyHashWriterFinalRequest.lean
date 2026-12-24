import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterDigestCleared

/-!
  # RV64 Finalize at both signing sites

  The argument is a live buffered SHA state and a writable,
  disjoint 32-byte result. The service computes from the state
  in memory. Its response may replace volatile registers and
  private scratch below the signing stack.

  Checked claims:
  * The linked Finalize method is loaded and executable.
  * The measured arguments meet the stack, output and length bounds.
  * Every checked request admits a concrete result.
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
variable {bytes script : List UInt8} {ret : Word} {entry : State} {body : TxBody}
open BtcLean.Sha256
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (respond)
open VerifyWitness (fill)


/-- Both Finalize sites require the same actual context and output
registers, with a checked return address in the caller. -/
structure FinalRequest (bytes : List UInt8) (ret : Word) (s : State) : Prop where
  /-- The linked symbol is the target. -/
  pc : s.pc = coreRV64Sha256FinalizeBase
  /-- All loaded bytes belong to the executable symbol. -/
  text : Text.Mapped coreRV64Sha256FinalizeBase coreRV64Sha256Finalize s.mem ∧
    TextAccess permissions coreRV64Sha256FinalizeBase coreRV64Sha256Finalize.size
  /-- The return link is an executable aligned instruction. -/
  link : s.regs 1 = ret ∧ TextAccess permissions ret 2
  /-- The arguments are the live receiver and the caller's buffer. -/
  args : s.regs 10 = context ∧ s.regs 11 = hashResult
  /-- The receiver is aligned and can be both read and overwritten. -/
  area : Span permissions.readable context 104 ∧ Span permissions.writable context 104 ∧
    context.toNat % 8 = 0
  /-- The digest can be written separately from the receiver. -/
  result : Span permissions.writable hashResult 32 ∧ DisjointRead context 104 hashResult 32
  /-- The private scratch space is readable, writable and below the signing stack. -/
  stack : s.regs 2 = hashFrame ∧ hashFrame.toNat % 16 = 0 ∧ 0x7000 ≤ hashFrame.toNat ∧
    Span permissions.readable 0x7000 (hashFrame.toNat - 0x7000) ∧
    Span permissions.writable 0x7000 (hashFrame.toNat - 0x7000)
  /-- Neither receiver nor result aliases scratch. -/
  apart : DisjointRead 0x7000 (hashFrame.toNat - 0x7000) context 104 ∧
    DisjointRead 0x7000 (hashFrame.toNat - 0x7000) hashResult 32
  /-- The message length in bits fits the SHA length word. -/
  fits : bytes.length < 2 ^ 61
  /-- The actual receiver represents the whole message. -/
  stream : Core.Sha.Buffered s.mem context bytes

/-- Finalize returns to the actual link and installs the result
computed from the two incoming pointers. Only private scratch may
vary in memory after that operation. -/
def FinalReply (s t : State) : Prop :=
  t.pc = s.regs 1 ∧ ParserKept s.regs t.regs ∧
  Framed (Core.Sha.finalize s.mem (s.regs 10) (s.regs 11)) t.mem
    0x7000 ((s.regs 2).toNat - 0x7000)

/-- Leaving private scratch unchanged gives an admitted return. -/
theorem finalReply_exists (s : State) : ∃ t, FinalReply s t :=
  ⟨⟨s.regs 1, s.regs, Core.Sha.finalize s.mem (s.regs 10) (s.regs 11)⟩,
    rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original caller's image, current registers and receiver
establish the entire Finalize request. -/
theorem DigestFrame.finalRequest (h : DigestFrame entry s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64Sha256FinalizeBase) (link : s.regs 1 = ret)
    (accessLink : TextAccess permissions ret 2)
    (ctx : s.regs 10 = context) (dest : s.regs 11 = hashResult)
    (fits : bytes.length < 2 ^ 61) (stream : Core.Sha.Buffered s.mem context bytes) :
    FinalRequest bytes ret s :=
  ⟨pc, ⟨(h.writes.image image).mapped size (imageIndex coreRV64Sha256FinalizeBase)
      rfl (by decide +kernel), executable .sha256Finalize (by decide +kernel)⟩,
    ⟨link, accessLink⟩, ⟨ctx, dest⟩,
    ⟨readable (by decide), writable (by decide) (by decide), by decide⟩,
    ⟨writable (by decide) (by decide), away (by decide)⟩,
    ⟨h.base.1, by decide, by decide, readable (by decide), writable (by decide) (by decide)⟩,
    ⟨away (by decide), away (by decide)⟩, fits, stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
