import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterDigestWrites

/-!
  # The live RV64 signing frame during both hash passes

  The same digest destination holds the first SHA result and
  then its hash. The receiver, destination and return slots have
  to survive every transition between the two passes.

  Checked claims:
  * Each framed update preserves the caller and both pointers.
  * Read-only setup blocks keep the complete frame.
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
variable {bytes hash : List UInt8} {ret : Word} {entry : State} {body : TxBody}
open BtcLean.Sha256
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (respond)
open VerifyWitness (fill)


/-- The live registers preserve both pointers between SHA calls
and the saved stack slots agree with the original signing entry. -/
structure DigestFrame (entry s : State) : Prop where
  /-- The signing stack and platform registers survive. -/
  base : s.regs 2 = hashFrame ∧ s.regs 3 = entry.regs 3 ∧ s.regs 4 = entry.regs 4
  /-- The saved receiver and output pointer refer to the actual objects. -/
  args : s.regs 8 = hashResult ∧ s.regs 20 = context
  /-- The return link, guard, digest pointer and callee saves are intact. -/
  saved : HashSaved entry.regs s.mem
  /-- All writes are within the signing routine's private stack and result. -/
  writes : ResultWrites entry.mem s.mem

/-- An ABI-preserving response with framed writes leaves the
caller ready for the next checked instruction. -/
theorem DigestFrame.advance (h : DigestFrame entry s)
    (kept : ParserKept s.regs t.regs) (changes : DigestChanges s.mem t.mem) :
    DigestFrame entry t := by
  unfold ParserKept at kept
  exact ⟨by simpa (disch := decide) only [kept] using h.base,
    by simpa (disch := decide) only [kept] using h.args, changes.saved h.saved,
    changes.writes h.writes⟩

/-- A read-only checked path that preserves the ABI registers
keeps the same caller ready for a service. -/
theorem DigestFrame.same (h : DigestFrame entry s)
    (kept : ParserKept s.regs t.regs) (mem : t.mem = s.mem) : DigestFrame entry t :=
  h.advance kept (by rw [mem]; exact fun _ _ _ _ _ => rfl)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
