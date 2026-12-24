import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterRehash

/-!
  # Returning the ordinary signing hash to the RV64 checker

  The caller's result area has received two SHA-256 digests.
  Its last contents survive the stack guard and return to the
  checker's original link. Nested scratch is private until then.

  Checked claims:
  * The epilogue restores the caller and retires the linked return.
  * All 32 bytes at the returned pointer form the specified digest.
  * Reads outside the private stack and result are unchanged.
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


/-- The signing return gives the original caller its registers,
actual digest pointer and each byte of the double hash. -/
structure MessagePost (s t : State) (digest : Hash256) : Prop where
  /-- The linked return targets the signature checker. -/
  pc : t.pc = coreRV64CheckECDSASignatureBase + 316
  /-- The ABI registers have their original values. -/
  restored : GetOp.Restored s.regs t.regs
  /-- The result pointer is the one the checker supplied. -/
  result : t.regs 10 = hashResult
  /-- Only the private stack and the result may change. -/
  frame : ResultWrites s.mem t.mem
  /-- The 32 result bytes are the specified digest. -/
  bytes : Core.ScriptRange t.mem hashResult (hashResult + 32) digest.bytes

/-- Reading the 32 bytes at the ABI return pointer gives the digest. -/
theorem MessagePost.digest {d : Hash256} (h : MessagePost s t d) :
    ShaReply.argument t.mem (t.regs 10) 32 = d.bytes := by
  have width : d.bytes.length = 32 := d.2
  rw [h.result]
  exact ShaReply.reads (by rw [width]; rfl) (by omega) h.bytes.contents

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After the second Finalize for any method, the loaded epilogue checks
the guard and returns the exact double hash to the original checker. -/
theorem DigestFrame.finishAt {method : UInt8} (h : DigestFrame entry s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (args : HashArgs method entry.mem entry.regs)
    (pc : s.pc = coreRV64SignatureHashBase + 788)
    (result : Core.ScriptRange s.mem hashResult (hashResult + 32) (sha256 (sha256 bytes))) :
    Returns permissions s fun out => MessagePost entry out (Script.Sighash.digest bytes) := by
  have current := h.writes.image image
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  obtain ⟨top, gp, tp⟩ := h.base
  have back := hashReturn mapped ex top gp tp h.saved args.2.1
    (by rw [args.1]; decide) (current.field size rfl (by decide)) (h.writes.guard guard)
  rw [← pc] at back
  obtain ⟨before, out, ran, ret, step, link, restored, addr, same⟩ := back
  exact ⟨before, out, ran, ret, step, link.trans args.1, restored,
    addr.trans args.2.2.1, by rw [same]; exact h.writes, by rw [same]; exact result⟩

/-- From the second Finalize return, the loaded epilogue checks
the guard and returns the exact double hash to the original checker. -/
theorem DigestFrame.finish (h : DigestFrame entry s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (args : HashArgs 1 entry.mem entry.regs)
    (pc : s.pc = coreRV64SignatureHashBase + 788)
    (result : Core.ScriptRange s.mem hashResult (hashResult + 32) (sha256 (sha256 bytes))) :
    Returns permissions s fun out => MessagePost entry out (Script.Sighash.digest bytes) :=
  h.finishAt image size guard args pc result

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
